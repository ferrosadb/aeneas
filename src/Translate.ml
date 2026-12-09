open Interp
open Types
open Values
open LlbcAst
open Contexts
module SA = SymbolicAst
module Micro = PureMicroPasses
open TranslateCore
open Errors
open Parallel

(** The local logger *)
let log = TranslateCore.log

(** The result of running the symbolic interpreter on a function:
    - the list of symbolic values used for the input values
    - the generated symbolic AST *)
type symbolic_fun_translation = symbolic_value list * SA.expr

(** Execute the symbolic interpreter on a function to generate a list of
    symbolic ASTs, for the forward function and the backward functions. *)
let translate_function_to_symbolics (trans_ctx : trans_ctx)
    (marked_ids : marked_ids) (fdef : fun_decl) :
    symbolic_fun_translation option =
  (* Debug *)
  [%ltrace name_to_string trans_ctx fdef.item_meta.name];

  match fdef.body with
  | StructuredBody _ ->
      (* Evaluate - note that [evaluate_function_symbolic synthesize] catches
         exceptions to at least generate a dummy body if we do not abort on failure. *)
      let synthesize = true in
      let inputs, symb =
        evaluate_function_symbolic synthesize trans_ctx marked_ids fdef
      in
      Some (inputs, Option.get symb)
  | TargetDispatchBody targets ->
      (* Multi-target dispatch: we don't run the symbolic interpreter, we
         directly build a [TargetDispatch] node. We still need dummy symbolic
         values for the inputs so that {!translate_function_to_pure_aux} can
         create the pure input variables. *)
      let _, fresh_sv_id = SymbolicValueId.fresh_stateful_generator () in
      let input_svs =
        List.map
          (fun ty ->
            let sv_id = fresh_sv_id () in
            { sv_id; sv_ty = ty })
          fdef.signature.inputs
      in
      Some (input_svs, SA.TargetDispatch (input_svs, targets))
  | _ -> None

(** Sanity check helper.

    Check that all the variables in a function declaration:
    - are bound variables
    - are well-bound *)
let check_fun_decl_vars_are_well_bound (trans_ctx : trans_ctx)
    (f : Pure.fun_decl) : unit =
  let span = f.item_meta.span in

  if !Config.sanity_checks then (
    match f.body with
    | None -> ()
    | Some body ->
        (* First, check the function without meta information *)
        let fmt_env = PrintPure.decls_ctx_to_fmt_env trans_ctx in
        (let f =
           {
             f with
             body =
               Option.map
                 (fun (body : Pure.fun_body) ->
                   { body with body = PureUtils.remove_meta body.body })
                 f.body;
           }
         in

         [%ldebug PrintPure.fun_decl_to_string fmt_env f];
         let fvars = PureUtils.texpr_get_fvars body.body in
         if not (Pure.FVarId.Set.is_empty fvars) then
           [%craise] span
             ("Internal errors: found unexpected fvars: "
             ^ Pure.FVarId.Set.to_string None fvars));

        [%ldebug PrintPure.fun_decl_to_string fmt_env f];
        let fvars = PureUtils.texpr_get_fvars body.body in
        if not (Pure.FVarId.Set.is_empty fvars) then
          [%craise] span
            ("Internal errors: found unexpected fvars: "
            ^ Pure.FVarId.Set.to_string None fvars);

        (* Open all the free variables: if there is a bound variable which is not well-bound,
           this will raise an exception *)
        let _, fresh_fvar_id = Pure.FVarId.fresh_stateful_generator () in
        let _ = PureUtils.open_all_fun_body fresh_fvar_id span body in
        ())
  else ()

(** Translate a function, by generating its forward and backward translations.

    [fun_sigs]: maps the forward/backward functions to their signatures. In case
    of backward functions, we also provide names for the outputs. TODO: maybe we
    should introduce a record for this. *)
let translate_function_to_pure_aux (trans_ctx : trans_ctx)
    (marked_ids : marked_ids)
    (pure_type_decls : Pure.type_decl Pure.TypeDeclId.Map.t)
    (pure_global_decls : Pure.global_decl GlobalDeclId.Map.t)
    (fun_sigs : SymbolicToPureCore.fun_sigs FunOrMethodId.Map.t)
    (fdef : fun_decl) : pure_fun_translation_no_loops =
  (* Debug *)
  [%ltrace
    name_to_string trans_ctx fdef.item_meta.name
    ^ ":\n"
    ^ fun_sig_to_string trans_ctx
        {
          item_binder_params = fdef.generics;
          item_binder_value = fdef.signature;
        }];

  (* Reject signatures that introduce an implied bound relating a higher-ranked
     (locally-bound) lifetime to a free one. This is also checked when translating
     the signature, but the body is translated through a separate entry point, so
     we check here too to cleanly skip the function rather than failing later when
     looking up its (untranslated) signature. *)
  TypesAnalysis.check_fun_decl_no_bound_free_implied_bounds
    trans_ctx.type_ctx.type_decls fdef;

  (* Compute the symbolic ASTs, if the function is transparent *)
  let symbolic_trans =
    translate_function_to_symbolics trans_ctx marked_ids fdef
  in

  (* Convert the symbolic ASTs to pure ASTs: *)

  (* Initialize the context *)
  let sv_to_var = SymbolicValueId.Map.empty in
  let fvars = Pure.FVarId.Map.empty in
  let fvars_tys = Pure.FVarId.Map.map (fun (v : Pure.fvar) -> v.ty) fvars in

  let calls = FunCallId.Map.empty in
  let recursive_type_decls =
    TypeDeclId.Set.of_list
      (List.filter_map
         (fun (tid, g) ->
           match g with
           | Charon.GAst.NonRecGroup _ -> None
           | RecGroup _ -> Some tid)
         (TypeDeclId.Map.bindings trans_ctx.type_ctx.type_decls_groups))
  in
  let type_ctx =
    {
      SymbolicToPureCore.type_infos = trans_ctx.type_ctx.type_infos;
      llbc_type_decls = trans_ctx.type_ctx.type_decls;
      type_decls = pure_type_decls;
      recursive_decls = recursive_type_decls;
    }
  in
  let fun_ctx =
    {
      SymbolicToPureCore.llbc_fun_decls = trans_ctx.fun_ctx.fun_decls;
      fun_infos = trans_ctx.fun_ctx.fun_infos;
    }
  in

  (* Compute the set of loops, and find better ids for them (starting at 0). *)
  let loop_ids_map =
    match symbolic_trans with
    | None -> LoopId.Map.empty
    | Some (_, ast) ->
        let m = ref LoopId.Map.empty in
        let _, fresh_loop_id = Pure.LoopId.fresh_stateful_generator () in

        let visitor =
          object
            inherit [_] SA.iter_expr as super

            method! visit_loop env loop =
              let _ =
                match LoopId.Map.find_opt loop.loop_id !m with
                | Some _ -> ()
                | None -> m := LoopId.Map.add loop.loop_id (fresh_loop_id ()) !m
              in
              super#visit_loop env loop
          end
        in
        visitor#visit_expr () ast;
        !m
  in

  let sg =
    ([%silent_unwrap] fdef.item_meta.span
       (FunOrMethodId.Map.find_opt (FunOrMethodId.Fun fdef.def_id) fun_sigs))
      .dsg
  in

  let _, fresh_fvar_id = Pure.FVarId.fresh_stateful_generator () in
  let ctx =
    {
      SymbolicToPureCore.span = fdef.item_meta.span;
      decls_ctx = trans_ctx;
      trans_global_decls = pure_global_decls;
      bid = None;
      sg;
      fun_sigs;
      (* Will need to be updated for the backward functions *)
      sv_to_var;
      fresh_fvar_id;
      fvars;
      fvars_tys;
      type_ctx;
      fun_ctx;
      fun_decl = fdef;
      forward_inputs = [];
      (* Initialized just below *)
      backward_inputs = RegionGroupId.Map.empty;
      backward_outputs = Collections.IntMap.empty;
      (* Empty for now *)
      calls;
      loop_ids_map;
      mk_return = None;
      mk_panic = None;
      mk_continue = None;
      mk_break = None;
      mut_borrow_to_consumed = BorrowId.Map.empty;
      var_id_to_default = Pure.FVarId.Map.empty;
      abs_id_to_info = AbsId.Map.empty;
      ignored_abs_ids = AbsId.Set.empty;
      meta_symb_places = SymbolicToPureCore.MetaSymbPlaceSet.empty;
    }
  in

  (* Add the forward inputs (the initialized input variables for the forward
     function)
  *)
  let ctx =
    match (LlbcAstUtils.body_as_body fdef.body, symbolic_trans) with
    | None, None -> ctx
    | Some body, Some (input_svs, _) ->
        let forward_input_vars = LlbcAstUtils.fun_body_get_input_vars body in
        let forward_input_varnames =
          List.map (fun (v : local) -> v.name) forward_input_vars
        in
        let input_svs = List.combine forward_input_varnames input_svs in
        let ctx, forward_inputs =
          SymbolicToPureValues.fresh_named_vars_for_symbolic_values input_svs
            ctx
        in
        { ctx with forward_inputs }
    | None, Some (input_svs, _) ->
        (* TargetDispatchBody: no structured body, but we have symbolic inputs.
           Use [None] names since we don't have local variable names. *)
        let input_svs = List.map (fun sv -> (None, sv)) input_svs in
        let ctx, forward_inputs =
          SymbolicToPureValues.fresh_named_vars_for_symbolic_values input_svs
            ctx
        in
        { ctx with forward_inputs }
    | _ -> [%craise] fdef.item_meta.span "Unreachable"
  in

  (* Add the backward inputs *)
  let ctx = { ctx with backward_inputs = RegionGroupId.Map.of_list [] } in

  (* Translate the function *)
  let f =
    match symbolic_trans with
    | None -> SymbolicToPure.translate_fun_decl ctx None
    | Some (_, ast) -> SymbolicToPure.translate_fun_decl ctx (Some ast)
  in

  (* Sanity check:
     - there are no free variables appearing in the body
     - all the variables are properly bound *)
  check_fun_decl_vars_are_well_bound trans_ctx f;

  (* *)
  f

let translate_function_to_pure (trans_ctx : trans_ctx) (marked_ids : marked_ids)
    (pure_type_decls : Pure.type_decl Pure.TypeDeclId.Map.t)
    (pure_global_decls : Pure.global_decl Pure.GlobalDeclId.Map.t)
    (fun_sigs : SymbolicToPureCore.fun_sigs FunOrMethodId.Map.t)
    (fdef : fun_decl) : pure_fun_translation_no_loops option =
  try
    Some
      (translate_function_to_pure_aux trans_ctx marked_ids pure_type_decls
         pure_global_decls fun_sigs fdef)
  with CFailure error ->
    let name = name_to_string trans_ctx fdef.item_meta.name in
    let name_pattern =
      try
        name_to_pattern_string (Some fdef.item_meta.span) trans_ctx
          fdef.item_meta.name
      with CFailure _ ->
        "(could not compute the name pattern due to a different error)"
    in
    [%warn_opt_span] error.span
      ("Could not translate the function '" ^ name
     ^ " because of previous error.\nName pattern: '" ^ name_pattern ^ "'"
     ^ "\nDefinition span: "
      ^ Errors.raw_span_to_string fdef.item_meta.span
      ^ compute_local_uses_error_message trans_ctx (IdFun fdef.def_id));
    None

type translated_crate = {
  type_decls : Pure.type_decl list;
  fun_decls : pure_fun_translation list;
  global_decls : Pure.global_decl list;
  trait_decls : Pure.trait_decl list;
  trait_impls : Pure.trait_impl list;
}

(* TODO: factor out the return type *)
let translate_crate_to_pure (crate : crate) (marked_ids : marked_ids) :
    trans_ctx * translated_crate =
  (* Debug *)
  [%ltrace ""];

  (* Compute the translation context *)
  let trans_ctx = compute_contexts crate in

  (* Translate all the type definitions *)
  let type_decls = SymbolicToPure.translate_type_decls trans_ctx in
  PureUtils.filtered_type_args :=
    List.fold_left
      (fun acc (d : Pure.type_decl) ->
        match d.builtin_info with
        | Some { keep_params = Some keep; _ } ->
            Pure.TypeDeclId.Map.add d.def_id keep acc
        | _ -> acc)
      Pure.TypeDeclId.Map.empty type_decls;

  (* Compute the type definition map *)
  let type_decls_map =
    Pure.TypeDeclId.Map.of_list
      (List.map (fun (def : Pure.type_decl) -> (def.def_id, def)) type_decls)
  in

  (* Translate the globals (remark: this does not translate their *bodies* (i.e.:
     their initialization functions), that are translated later, at the same time
     as the "regular" functions) *)
  let global_decls =
    let num_decls = GlobalDeclId.Map.cardinal crate.global_decls in
    ProgressBar.with_reporter num_decls "Translated globals: " (fun report ->
        List.filter_map
          (fun (global : global_decl) ->
            try
              let g = SymbolicToPure.translate_global trans_ctx global in
              report 1;
              Some g
            with CFailure error ->
              let name = name_to_string trans_ctx global.item_meta.name in
              let name_pattern =
                try
                  name_to_pattern_string (Some global.item_meta.span) trans_ctx
                    global.item_meta.name
                with CFailure _ ->
                  "(could not compute the name pattern due to a different \
                   error)"
              in
              [%warn_opt_span] error.span
                ("Could not translate the global declaration '" ^ name
               ^ " because of previous error\nName pattern: '" ^ name_pattern
               ^ "'" ^ "\nDefinition span: "
                ^ Errors.raw_span_to_string global.item_meta.span
                ^ compute_local_uses_error_message trans_ctx
                    (IdGlobal global.def_id));
              None)
          (GlobalDeclId.Map.values trans_ctx.global_decls_to_extract))
  in
  let global_decls_map =
    GlobalDeclId.Map.of_list
      (List.map (fun (d : Pure.global_decl) -> (d.def_id, d)) global_decls)
  in

  (* Compute the function signatures for the whole crate *)
  let fun_sigs =
    let fun_decl_sigs =
      List.filter_map
        (fun (fdef : LlbcAst.fun_decl) ->
          try
            [%ltrace
              "Translating the signature of: "
              ^ name_to_string trans_ctx fdef.item_meta.name];
            let open SymbolicToPureTypes in
            let sg = translate_fun_sigs_from_decl trans_ctx fdef in
            Some (FunOrMethodId.Fun fdef.def_id, sg)
          with CFailure error ->
            let name = name_to_string trans_ctx fdef.item_meta.name in
            let name_pattern =
              try
                name_to_pattern_string (Some fdef.item_meta.span) trans_ctx
                  fdef.item_meta.name
              with CFailure _ ->
                "(could not compute the name pattern due to a different error)"
            in
            [%warn_opt_span] error.span
              ("Could not translate the function signature of '" ^ name
             ^ " because of previous error\nName pattern: '" ^ name_pattern
             ^ "'" ^ "\nDefinition span: "
              ^ Errors.raw_span_to_string fdef.item_meta.span
              ^ compute_local_uses_error_message trans_ctx (IdFun fdef.def_id));
            None)
        (FunDeclId.Map.values trans_ctx.fun_ctx.to_extract)
    in

    let method_sigs =
      let translate_method_sig (trait_decl : LlbcAst.trait_decl)
          (method_id : TraitMethodId.id)
          (bound_method : LlbcAst.trait_method Types.binder) =
        (* Unsupported constructs inside a signature raise [CFailure] from an assert. Left
           uncaught it aborts the whole run with a stack trace and no output, which hides every
           other item behind one bad signature. Report it and drop the method instead, the way
           function signatures are handled below. *)
        try
          let sg =
            SymbolicToPureTypes.translate_flat_trait_method_sigs trans_ctx
              trait_decl method_id bound_method
          in
          Some (FunOrMethodId.Method (trait_decl.def_id, method_id), sg)
        with CFailure error ->
          [%warn_opt_span] error.span
            ("Could not translate the signature of method '"
            ^ name_to_string trans_ctx bound_method.binder_value.item_meta.name
            ^ "' of trait '"
            ^ name_to_string trans_ctx trait_decl.item_meta.name
            ^ "': the construct is not supported, the method is dropped");
          None
      in
      let translate_trait_methods (trait_decl : LlbcAst.trait_decl) =
        let methods =
          TraitDeclId.Map.find trait_decl.def_id
            trans_ctx.trait_methods_to_extract
        in
        List.filter_map
          (fun (method_id, bound_method) ->
            translate_method_sig trait_decl method_id bound_method)
          (TraitMethodId.Map.to_list methods)
      in
      let entries =
        List.concat
          (List.map translate_trait_methods
             (TraitDeclId.Map.values trans_ctx.trait_decls_to_extract))
      in
      FunOrMethodId.Map.of_list entries
    in

    FunOrMethodId.Map.of_list
      (FunOrMethodId.Map.bindings method_sigs @ fun_decl_sigs)
  in

  (* Translate all the functions.

     Remark: [translate_function_to_pure] catches errors of type [CFailure]
     to allow the compilation to make progress.

     We do it in two steps: the opaque functions first, then the transparent functions.
  *)
  let pure_translations =
    let funs = FunDeclId.Map.values trans_ctx.fun_ctx.to_extract in
    (* Split between opaque and transparent *)
    let opaque, transparent =
      List.partition
        (fun (d : fun_decl) -> not (LlbcAstUtils.body_is_translatable d.body))
        funs
    in

    (* Reorder the transparent functions to have the biggest first:
       because the execution is parallel, we want to start processing the bigger
       functions as early as possible.

       TODO: this doesn't seem to have much effect.
    *)
    let transparent =
      if !Config.parallel then
        let funs =
          List.map
            (fun f -> (f, LlbcAstUtils.compute_fun_decl_size f))
            transparent
        in
        List.map fst (List.sort (fun (_, n) (_, n') -> n' - n) funs)
      else transparent
    in

    (* Assign size-based ranks (rank 1 = biggest):
       transparent functions are already sorted by decreasing size *)
    let n_transparent = List.length transparent in
    let transparent_ranked = List.mapi (fun i f -> (i + 1, f)) transparent in
    let opaque_ranked =
      List.mapi (fun i f -> (n_transparent + i + 1, f)) opaque
    in

    let diagnose_transl_data : (string * float * int * int) list ref = ref [] in
    let diagnose_transl_mutex = Mutex.create () in

    (* Process a function *)
    let process (kind : string) (funs : (int * fun_decl) list) =
      let num_decls = List.length funs in
      (* Bound the work in flight: the translation of one large function holds its whole
         symbolic body, so letting the pool start every function at once multiplies the
         biggest working sets. The budget is in statement counts, which is the size
         measure already used to order the work; two of the largest functions in flight at
         once keeps the bound proportional to the crate instead of to the core count. *)
      let biggest =
        List.fold_left
          (fun acc (_, f) ->
            Stdlib.max acc (LlbcAstUtils.compute_fun_decl_size f))
          0 funs
      in
      let budget =
        if !Config.parallel_budget > 0 then !Config.parallel_budget
        else Stdlib.max 1 (2 * biggest)
      in
      let max_jobs =
        if !Config.max_parallel_jobs > 0 then !Config.max_parallel_jobs
        else
          max_jobs_for ~available_mb:(available_memory_mb ())
            ~cores:(Domain.recommended_domain_count ())
      in
      let max_jobs =
        jobs_for_diagnosis ~diagnose_memory:!Config.diagnose_memory ~max_jobs
      in
      ProgressBar.with_parallel_reporter num_decls
        ("Translated " ^ kind ^ " functions: ")
        (fun report ->
          parallel_filter_map_bounded
            ~cost:(fun (_, f) -> LlbcAstUtils.compute_fun_decl_size f)
            ~budget ~max_jobs
            (fun (rank, x) ->
              let start =
                if !Config.diagnose_translation then Unix.gettimeofday ()
                else 0.0
              in
              let live_before =
                if !Config.diagnose_memory then (Gc.quick_stat ()).Gc.live_words
                else 0
              in
              let size = LlbcAstUtils.compute_fun_decl_size x in
              let name = name_to_string trans_ctx x.item_meta.name in
              if !Config.diagnose_memory then
                Diagnose.log_running ~name ~live_words:live_before ~size ~rank;
              let f =
                translate_function_to_pure trans_ctx marked_ids type_decls_map
                  global_decls_map fun_sigs x
              in
              if !Config.memory_limit_mb > 0 then begin
                let live = (Gc.quick_stat ()).Gc.live_words in
                if
                  Diagnose.over_budget ~limit_mb:!Config.memory_limit_mb
                    ~live_words:live
                then begin
                  prerr_endline
                    (Diagnose.budget_message ~limit_mb:!Config.memory_limit_mb
                       ~live_words:live ~last:name);
                  exit 3
                end
              end;
              if !Config.diagnose_memory then begin
                (* Streamed, not collected: a run killed at a memory ceiling still names
                   the last function it finished, and the next one is the suspect. *)
                let live_after = (Gc.quick_stat ()).Gc.live_words in
                Diagnose.log_memory
                  ~name:(name_to_string trans_ctx x.item_meta.name)
                  ~delta_words:(live_after - live_before) ~live_words:live_after
                  ~size:(LlbcAstUtils.compute_fun_decl_size x)
                  ~rank
              end;
              if !Config.diagnose_translation then begin
                let elapsed = Unix.gettimeofday () -. start in
                let fname = name_to_string trans_ctx x.item_meta.name in
                let size = LlbcAstUtils.compute_fun_decl_size x in
                Mutex.lock diagnose_transl_mutex;
                diagnose_transl_data :=
                  (fname, elapsed, size, rank) :: !diagnose_transl_data;
                Mutex.unlock diagnose_transl_mutex
              end;
              report 1;
              f)
            funs)
    in

    let opaque = process "opaque" opaque_ranked in
    let transparent = process "transparent" transparent_ranked in

    (* Print -diagnose-translation results *)
    if !Config.diagnose_translation then begin
      let sorted =
        List.sort
          (fun (_, t1, _, _) (_, t2, _, _) -> Float.compare t2 t1)
          !diagnose_transl_data
      in
      let limit = !Config.diagnose_limit in
      let to_print =
        if limit >= 0 then Collections.List.prefix limit sorted else sorted
      in
      Printf.printf "\n=== Translation time per function ===\n";
      List.iter
        (fun (name, time, size, rank) ->
          Printf.printf "  %s: %.4fs (size: %d, rank: %d)\n" name time size rank)
        to_print
    end;

    opaque @ transparent
  in

  (* Translate the trait declarations *)
  let trait_decls =
    let num_decls = TraitDeclId.Map.cardinal crate.trait_decls in
    ProgressBar.with_reporter num_decls "Translated trait declarations: "
      (fun report ->
        List.filter_map
          (fun d ->
            try
              let d = SymbolicToPure.translate_trait_decl trans_ctx d in
              report 1;
              Some d
            with CFailure error ->
              let name = name_to_string trans_ctx d.item_meta.name in
              let name_pattern =
                try
                  name_to_pattern_string (Some d.item_meta.span) trans_ctx
                    d.item_meta.name
                with CFailure _ ->
                  "(could not compute the name pattern due to a different \
                   error)"
              in
              [%warn_opt_span] error.span
                ("Could not translate the trait declaration '" ^ name
               ^ " because of previous error\nName pattern: '" ^ name_pattern
               ^ "'" ^ "\nDefinition span: "
                ^ Errors.raw_span_to_string d.item_meta.span
                ^ compute_local_uses_error_message trans_ctx
                    (IdTraitDecl d.def_id));
              None)
          (TraitDeclId.Map.values trans_ctx.trait_decls_to_extract))
  in

  (* Translate the trait implementations *)
  let trait_impls =
    let num_decls = TraitImplId.Map.cardinal crate.trait_impls in
    ProgressBar.with_reporter num_decls "Translated trait impls: "
      (fun report ->
        List.filter_map
          (fun d ->
            try
              let d = SymbolicToPure.translate_trait_impl trans_ctx d in
              report 1;
              Some d
            with CFailure error ->
              let name = name_to_string trans_ctx d.item_meta.name in
              let name_pattern =
                try
                  name_to_pattern_string (Some d.item_meta.span) trans_ctx
                    d.item_meta.name
                with CFailure _ ->
                  "(could not compute the name pattern due to a different \
                   error)"
              in
              [%warn_opt_span] error.span
                ("Could not translate the trait instance '" ^ name
               ^ " because of previous error\nName pattern: '" ^ name_pattern
               ^ "'" ^ "\nDefinition span: "
                ^ Errors.raw_span_to_string d.item_meta.span
                ^ compute_local_uses_error_message trans_ctx
                    (IdTraitImpl d.def_id));
              None)
          (TraitImplId.Map.values trans_ctx.trait_impls_to_extract))
  in

  (* Apply the micro-passes *)
  let pure_translations =
    Micro.apply_passes_to_pure_fun_translations crate trans_ctx type_decls
      trait_impls pure_translations
  in

  (* Return *)
  ( trans_ctx,
    {
      type_decls;
      fun_decls = pure_translations;
      global_decls;
      trait_decls;
      trait_impls;
    } )

type gen_ctx = ExtractBase.extraction_ctx

type gen_config = {
  extract_types : bool;
  extract_decreases_clauses : bool;
  extract_template_decreases_clauses : bool;
  extract_fun_decls : bool;
  extract_trait_decls : bool;
  extract_trait_impls : bool;
  extract_transparent : bool;
      (** If [true], extract the transparent declarations, otherwise ignore. *)
  extract_opaque : bool;
      (** If [true], extract the opaque declarations, otherwise ignore.

          For now, this controls only the opaque *functions*, not the opaque
          globals or types. TODO: update this. This is not trivial if we want to
          extract the opaque types in an opaque module, because some non-opaque
          types may refer to opaque types and vice-versa. *)
  extract_globals : bool;
      (** If [true], generate a definition/declaration for top-level (global)
          declarations *)
  interface : bool;
      (** [true] if we generate an interface file, [false] otherwise. For now,
          this only impacts whether we use [val] or [assume val] for the opaque
          definitions. In the future, we might want to extract all the
          declarations in an interface file, together with an implementation
          file if needed. *)
}

(** Returns the pair: (has opaque type decls, has opaque fun decls).

    [filter_builtin]: if [true], do not consider as opaque the external
    definitions that we will map to definitions from the standard library. *)
let crate_has_opaque_non_builtin_decls (ctx : gen_ctx) (filter_builtin : bool) :
    bool * bool =
  let types, funs =
    LlbcAstUtils.crate_get_opaque_non_builtin_decls ctx.crate filter_builtin
      ctx.trans_ctx.type_ctx.to_extract ctx.trans_ctx.fun_ctx.to_extract
  in
  [%ldebug
    "- opaque types:\n"
    ^ String.concat "\n\n"
        (List.map
           (fun (d : type_decl) ->
             name_to_string ctx.trans_ctx d.item_meta.name)
           types)
    ^ "\n\n- opaque funs:\n"
    ^ String.concat "\n\n"
        (List.map
           (fun (d : fun_decl) -> name_to_string ctx.trans_ctx d.item_meta.name)
           funs)];
  (types <> [], funs <> [])

(** Export a type declaration.

    It may happen that we have to extract extra information/instructions. For
    instance, we might need to define some projector notations. This is why we
    have the two booleans [extract_decl] and [extract_extra_info]. If
    [extract_decl] is [true], then we extract the type declaration. If
    [extract_extra_info] is [true], we extract this extra information (after the
    declaration, if both booleans are [true]). *)
let export_type (fmt : Format.formatter) (config : gen_config) (ctx : gen_ctx)
    (type_decl_group : Pure.TypeDeclId.Set.t) (kind : ExtractBase.decl_kind)
    (def : Pure.type_decl) (extract_decl : bool) (extract_extra_info : bool) :
    unit =
  (* Update the kind, if the type is opaque *)
  let is_opaque, kind =
    match def.kind with
    | Enum _ | Struct _ -> (false, kind)
    | Opaque ->
        let kind =
          if config.interface then ExtractBase.Declared else ExtractBase.Builtin
        in
        (true, kind)
  in
  (* Extract, if the config instructs to do so (depending on whether the type
     is opaque or not). Remark: we don't check if the definitions are builtin
     here but in the function [export_types_group]: the reason is that if one
     definition in the group is builtin, then we must check that all the
     definitions are marked builtin *)
  let extract =
    (is_opaque && config.extract_opaque)
    || ((not is_opaque) && config.extract_transparent)
  in
  if extract then (
    if extract_decl then (
      Extract.extract_type_decl ctx fmt type_decl_group kind def;
      EmitJson.record_type_if_enabled ctx def);
    if extract_extra_info then
      Extract.extract_type_decl_extra_info ctx fmt kind def)

(** Export a group of types.

    [is_rec]: [true] if the types are recursive. Necessarily [true] if there is
    > 1 type to extract. *)
let export_types_group (fmt : Format.formatter) (config : gen_config)
    (ctx : gen_ctx) (is_rec : bool) (ids : Pure.TypeDeclId.id list) : unit =
  assert (ids <> []);
  let export_type = export_type fmt config ctx in
  let ids_set = Pure.TypeDeclId.Set.of_list ids in
  let export_type_decl kind id = export_type ids_set kind id true false in
  let export_type_extra_info kind id = export_type ids_set kind id false true in

  (* Rem.: we shouldn't have (mutually) recursive opaque types *)
  let num_decls = List.length ids in
  let is_mut_rec = num_decls > 1 in
  let kind_from_index i =
    if not is_mut_rec then
      if is_rec then ExtractBase.SingleRec else ExtractBase.SingleNonRec
    else if i = 0 then ExtractBase.MutRecFirst
    else if i = num_decls - 1 then ExtractBase.MutRecLast
    else ExtractBase.MutRecInner
  in

  (* Retrieve the declarations - note that some of them might have been ignored in
     case of errors *)
  let defs =
    List.filter_map
      (fun id -> Pure.TypeDeclId.Map.find_opt id ctx.trans_types)
      ids
  in

  (* Check if the definition are builtin - if yes they must be ignored.
     Note that if one definition in the group is builtin, then all the
     definitions must be builtin *)
  let builtin =
    let open ExtractBuiltin in
    let types_map = builtin_types_map () in
    List.map
      (fun (def : Pure.type_decl) ->
        match_name_find_opt ctx.trans_ctx def.item_meta.name types_map <> None)
      defs
  in

  let dont_extract (d : Pure.type_decl) : bool =
    match d.kind with
    | Enum _ | Struct _ -> not config.extract_transparent
    | Opaque -> not config.extract_opaque
  in
  let contains_opaque =
    List.exists (fun (d : Pure.type_decl) -> d.kind = Opaque) defs
  in

  if List.exists (fun b -> b) builtin then
    (* Sanity check *)
    assert (List.for_all (fun b -> b) builtin)
  else if List.exists dont_extract defs then
    (* Check if we have to ignore declarations *)
    (* Sanity check *)
    assert (List.for_all dont_extract defs)
  else (
    (* Extract the type declarations. *)

    (* Save the fact that we extract opaque definitions, if we do *)
    ctx.extracted_opaque := contains_opaque || !(ctx.extracted_opaque);

    (* Because some declaration groups are delimited, we wrap the declarations
       between [{start,end}_type_decl_group].

       Ex.:
       ====
       When targeting HOL4, the calls to [{start,end}_type_decl_group] would generate
       the [Datatype] and [End] delimiters in the snippet of code below:

       {[
         Datatype:
           tree =
             TLeaf 'a
           | TNode node ;

           node =
             Node (tree list)
         End
       ]}
    *)
    Extract.start_type_decl_group ctx fmt is_rec defs;
    List.iteri
      (fun i def ->
        let kind = kind_from_index i in
        export_type_decl kind def)
      defs;
    Extract.end_type_decl_group fmt is_rec defs;

    (* Export the extra information (ex.: [Arguments] instructions in Coq) *)
    List.iteri
      (fun i def ->
        let kind = kind_from_index i in
        export_type_extra_info kind def)
      defs)

(** Utility.

    Export a group of functions, used by {!export_functions_group}.

    We need this because for every function in Rust we may generate several
    functions in the translation (a forward function, several backward
    functions, loop functions, etc.). Those functions might call each other in
    different ways. In particular, they may be mutually recursive, in which case
    we might be able to group them into several groups of mutually recursive
    definitions, etc. For this reason, {!export_functions_group} computes the
    dependency graph of the functions as well as their strongly connected
    components, and gives each SCC at a time to {!export_functions_group_scc}.

    Rem.: this function only extracts the function *declarations*. It doesn't
    extract the decrease clauses, nor does it extract the unit tests.

    Rem.: this function doesn't check [config.extract_fun_decls]: it should have
    been checked by the caller. *)
let export_functions_group_scc (fmt : Format.formatter) (config : gen_config)
    (ctx : gen_ctx) (is_rec : bool) (decls : Pure.fun_decl list) : unit =
  (* Utility to check whether a function has a decrease clause *)
  let has_decreases_clause (def : Pure.fun_decl) : bool =
    PureUtils.FunLoopIdSet.mem (def.def_id, def.loop_id)
      ctx.functions_with_decreases_clause
  in

  (* Extract the function declarations *)
  (* Check if the functions are mutually recursive *)
  let is_mut_rec = List.length decls > 1 in
  assert ((not is_mut_rec) || is_rec);
  let decls_length = List.length decls in
  (* We open and close the declaration group with [{start, end}_fun_decl_group].

     Some backends require the groups to be delimited. For instance, if we target
     HOL4, the calls to [{start, end}_fun_decl_group] would generate the
     [val ... = Define `] and [`] delimiters in the snippet of code below:

     {[
       val ... = Define `
         (even (i : num) : bool result = if i = 0 then Return T else odd (i - 1)) /\
         (odd (i : num) : bool result = if i = 0 then Return F else even (i - 1))
       `
     ]}

     TODO: in practice splitting the code this way doesn't work so well: merge
     the start/end decl group functions with the extract_fun_decl function?
  *)
  (* Filter the definitions - we generate a list of continuations *)
  let extract_defs =
    List.mapi
      (fun i (def : Pure.fun_decl) ->
        [%ltrace name_to_string ctx.trans_ctx def.Pure.item_meta.name];
        let is_opaque = Option.is_none def.Pure.body in
        let kind =
          if is_opaque then
            if config.interface then ExtractBase.Declared
            else ExtractBase.Builtin
          else if not is_rec then ExtractBase.SingleNonRec
          else if is_mut_rec then
            (* If the functions are mutually recursive, we need to distinguish:
             * - the first of the group
             * - the last of the group
             * - the inner functions
             *)
            if i = 0 then ExtractBase.MutRecFirst
            else if i = decls_length - 1 then ExtractBase.MutRecLast
            else ExtractBase.MutRecInner
          else ExtractBase.SingleRec
        in
        let has_decr_clause =
          has_decreases_clause def && config.extract_decreases_clauses
        in
        (* Check if the definition needs to be filtered or not *)
        if
          ((not is_opaque) && config.extract_transparent)
          || (is_opaque && config.extract_opaque)
        then
          Some
            (fun () ->
              Extract.extract_fun_decl ctx fmt kind has_decr_clause def;
              EmitJson.record_fun_if_enabled ctx def)
        else None)
      decls
  in
  let extract_defs = List.filter_map (fun x -> x) extract_defs in
  if extract_defs <> [] then (
    (* Save the fact that we extract opaque definitions, if we do *)
    let contains_opaque =
      List.exists (fun (d : Pure.fun_decl) -> Option.is_none d.body) decls
    in
    ctx.extracted_opaque := contains_opaque || !(ctx.extracted_opaque);

    Extract.start_fun_decl_group ctx fmt is_rec decls;
    List.iter (fun f -> f ()) extract_defs;
    Extract.end_fun_decl_group fmt is_rec decls)

(** Extract the decreases-clause template bodies for a list of function
    declarations (typically a function together with the loops it contains).

    Does nothing unless [config.extract_template_decreases_clauses] is set. *)
let export_fun_decls_decreases_templates (fmt : Format.formatter)
    (config : gen_config) (ctx : gen_ctx) (decls : Pure.fun_decl list) : unit =
  if config.extract_template_decreases_clauses then
    (* Utility to check whether a function has a decrease clause *)
    let has_decreases_clause (def : Pure.fun_decl) : bool =
      PureUtils.FunLoopIdSet.mem (def.def_id, def.loop_id)
        ctx.functions_with_decreases_clause
    in
    let extract_decrease decl =
      if has_decreases_clause decl then
        match Config.backend () with
        | Lean ->
            Extract.extract_template_lean_termination_and_decreasing ctx fmt
              decl
        | FStar -> Extract.extract_template_fstar_decreases_clause ctx fmt decl
        | Coq ->
            raise (Failure "Coq doesn't have decreases/termination clauses")
        | HOL4 ->
            raise (Failure "HOL4 doesn't have decreases/termination clauses")
    in
    List.iter extract_decrease decls

(** Reorder a list of (already flattened) function declarations into mutually
    recursive subgroups and extract each subgroup.

    Does nothing unless [config.extract_fun_decls] is set. Per-declaration
    filtering (transparent/opaque) is handled by {!export_functions_group_scc}.
*)
let export_fun_decls_scc (fmt : Format.formatter) (config : gen_config)
    (ctx : gen_ctx) (decls : Pure.fun_decl list) : unit =
  if config.extract_fun_decls then
    (* Group the mutually recursive definitions *)
    let subgroups = ReorderDecls.group_reorder_fun_decls decls in
    (* Extract the subgroups *)
    List.iter
      (fun (is_rec, decls) ->
        export_functions_group_scc fmt config ctx is_rec decls)
      subgroups

(** Export a group of function declarations.

    In case of (non-mutually) recursive functions, we use a simple procedure to
    check if the forward and backward functions are mutually recursive. *)
let export_functions_group (fmt : Format.formatter) (config : gen_config)
    (ctx : gen_ctx) (pure_ls : pure_fun_translation list) : unit =
  (* Check if the definition are builtin - if yes they must be ignored.
     Note that if one definition in the group is builtin, then all the
     definitions must be builtin *)
  let builtin =
    let open ExtractBuiltin in
    let funs_map = builtin_funs_map () in
    List.map
      (fun (trans : pure_fun_translation) ->
        match_name_find_opt ctx.trans_ctx trans.f.item_meta.name funs_map
        <> None)
      pure_ls
  in

  if List.exists (fun b -> b) builtin then
    (* Sanity check *)
    assert (List.for_all (fun b -> b) builtin)
  else (
    (* Extract the decrease clauses template bodies. We only generate them for
       the forward functions and the loops (not the decomposed loop bodies). *)
    List.iter
      (fun f ->
        export_fun_decls_decreases_templates fmt config ctx (f.f :: f.loops))
      pure_ls;

    (* Flatten the translated functions (concatenate the functions with
       the declarations introduced for the loops) *)
    let decls =
      List.concat
        (List.map (fun f -> List.append (f.loops @ f.bodies) [ f.f ]) pure_ls)
    in

    (* Extract the function definitions *)
    export_fun_decls_scc fmt config ctx decls;

    (* Insert unit tests for functions marked with #[verify::test] *)
    List.iter
      (fun trans -> Extract.extract_unit_test_if_marked ctx fmt trans.f)
      pure_ls)

(** Export a global declaration.

    A global (a [const]/[static] item) is defined as a call to the translation
    of its initializer function. If the initializer contains loops, we extract
    those loops (and their decomposed bodies) as ordinary auxiliary functions,
    which we emit *before* the global declaration itself so that the global body
    can refer to them. *)
let export_global (fmt : Format.formatter) (config : gen_config) (ctx : gen_ctx)
    (id : GlobalDeclId.id) : unit =
  let global_decls = ctx.trans_ctx.crate.global_decls in
  let global = GlobalDeclId.Map.find id global_decls in
  let global_init =
    Option.get (Charon.GAstUtils.init_fun_id_of_global global)
  in
  let trans =
    [%silent_unwrap_opt_span] None
      (ExtractBase.ctx_lookup_fun_decl_info ctx global_init)
  in
  let body = trans.f in

  let is_opaque = Option.is_none body.Pure.body in

  (* Save the fact that we extract opaque definitions, if we do *)
  ctx.extracted_opaque := is_opaque || !(ctx.extracted_opaque);

  (* Check if it is a builtin global - if yes, we ignore it (together with the
     auxiliary functions introduced for the loops it may contain) because we
     map the definition to one in the standard library *)
  let is_builtin =
    let open ExtractBuiltin in
    match_name_find_opt ctx.trans_ctx global.item_meta.name
      (builtin_globals_map ())
    <> None
  in

  (* We ignore the anonymous constants (i.e., the promoted constants): the
     reads of those constants are replaced with calls to their initializers
     (see [PrePasses.anon_consts_to_calls]), which are then inlined (see
     [PureMicroPassesGeneral.inline_anon_const_initializers]) *)
  let is_anon_const = LlbcAstUtils.global_decl_is_anon_const global in

  (* Check if we extract the global itself *)
  let extract =
    config.extract_globals
    && (((not is_opaque) && config.extract_transparent)
       || (is_opaque && config.extract_opaque))
    && (not is_builtin) && not is_anon_const
  in
  if extract then (
    (* We don't wrap global declaration groups between calls to functions
       [{start, end}_global_decl_group] (which don't exist): global declaration
       groups are always singletons, so the [extract_global_decl] function
       takes care of generating the delimiters.

       However, the global initializer may contain loops, which are extracted as
       separate auxiliary functions. We extract them before extracting the global
       itself, mirroring what {!export_functions_group} does for regular
       functions: the decreases-clause templates for the loops, then the auxiliary
       function definitions. *)
    export_fun_decls_decreases_templates fmt config ctx trans.loops;
    export_fun_decls_scc fmt config ctx (trans.loops @ trans.bodies);

    let pure_global = GlobalDeclId.Map.find_opt id ctx.trans_globals in
    Extract.extract_global_decl ctx fmt pure_global body config.interface;
    Option.iter (EmitJson.record_global_if_enabled ctx) pure_global)

let trait_decl_is_builtin (ctx : gen_ctx) (id : Pure.trait_decl_id) : bool =
  let trait_decl =
    [%silent_unwrap_opt_span] None
      (TraitDeclId.Map.find_opt id ctx.trans_trait_decls)
  in
  let open ExtractBuiltin in
  Option.is_some
    (match_name_find_opt ctx.trans_ctx trait_decl.item_meta.name
       (builtin_trait_decls_map ()))

let trait_impl_is_builtin (ctx : gen_ctx) (id : Pure.trait_impl_id) : bool =
  let trait_impl =
    [%silent_unwrap_opt_span] None
      (TraitImplId.Map.find_opt id ctx.trans_trait_impls)
  in
  (* The trait declaration may be outside the translation set: a filtered extraction, or an impl of
     a trait that lives in a crate left opaque. This lookup used to be [Map.find], which turned that
     into a [Not_found] that killed the whole run instead of skipping one impl. An impl whose trait
     was not translated cannot be modelled, so skip it and name it. *)
  match
    Pure.TraitDeclId.Map.find_opt trait_impl.impl_trait.trait_decl_id
      ctx.trans_trait_decls
  with
  | None ->
      [%warn_opt_span] (Some trait_impl.item_meta.span)
        ("Skipping the trait implementation '" ^ trait_impl.name
       ^ "': its trait declaration is not part of the translation");
      true
  | Some trait_decl ->
      let builtin_info =
        let open ExtractBuiltin in
        match
          TraitImplId.Map.find_opt trait_impl.def_id ctx.crate.trait_impls
        with
        | None -> None
        | Some crate_impl ->
            match_name_with_generics_find_opt ctx.trans_ctx
              trait_decl.item_meta.name crate_impl.impl_trait.generics
              (builtin_trait_impls_map ())
      in
      Option.is_some builtin_info

(** Export a trait declaration. *)
let export_trait_decl ?(hole = false) (fmt : Format.formatter)
    (_config : gen_config) (ctx : gen_ctx) (trait_decl_id : Pure.trait_decl_id)
    (extract_decl : bool) (extract_extra_info : bool) : unit =
  let trait_decl =
    [%silent_unwrap_opt_span] None
      (TraitDeclId.Map.find_opt trait_decl_id ctx.trans_trait_decls)
  in
  (* Check if the trait declaration is builtin, in which case we ignore it *)
  if not (trait_decl_is_builtin ctx trait_decl_id) then (
    let ctx = { ctx with trait_decl_id = Some trait_decl.def_id } in
    if extract_decl then (
      Extract.extract_trait_decl ~hole ctx fmt trait_decl;
      EmitJson.record_trait_decl_if_enabled ctx trait_decl);
    if extract_extra_info then
      Extract.extract_trait_decl_extra_info ctx fmt trait_decl)
  else ()

(** Export a trait implementation. *)
let export_trait_impl ?(hole = false) (fmt : Format.formatter)
    (_config : gen_config) (ctx : gen_ctx) ~(is_rec : bool)
    (trait_impl_id : Pure.trait_impl_id) : unit =
  (* Lookup the definition *)
  let trait_impl =
    [%silent_unwrap_opt_span] None
      (TraitImplId.Map.find_opt trait_impl_id ctx.trans_trait_impls)
  in
  if not (trait_impl_is_builtin ctx trait_impl_id) then (
    Extract.extract_trait_impl ~hole ctx fmt ~is_rec trait_impl;
    EmitJson.record_trait_impl_if_enabled ctx trait_impl)

(** Print [print] into a formatter of its own; [Some text] if it completed,
    [None] if it raised [CFailure]. The formatter copies [fmt]'s margins and
    opens the same vertical box at indentation 0, so the text is what [fmt]
    would have printed. *)
let render_isolated ?(strict = false) (fmt : Format.formatter)
    (print : Format.formatter -> unit) : string option =
  let errors_before = List.length !Errors.error_list in
  let buf = Buffer.create 4096 in
  let gfmt = Format.formatter_of_buffer buf in
  (* Both limits at once: setting the margin and then the maximum indentation one at a time
     depends on the order and on the previous geometry, and a wrong margin re-breaks every line
     of the file. Checked, because a mismatch would show up only as a reformatted file. *)
  let geometry = Format.pp_get_geometry fmt () in
  Format.pp_set_geometry gfmt ~max_indent:geometry.max_indent
    ~margin:geometry.margin;
  assert (Format.pp_get_geometry gfmt () = geometry);
  (* The file's formatter measures text in bytes ([extract_file]); OCaml 5.4+ defaults to UTF-8
     scalar width, which re-breaks every line holding a [×] or a [→]. *)
  FormatCompat.use_byte_width gfmt;
  Format.pp_open_vbox gfmt 0;
  let ok =
    try
      print gfmt;
      true
    with CFailure _ -> false
  in
  Format.pp_close_box gfmt ();
  Format.pp_print_flush gfmt ();
  (* [strict]: printing that reported an error (a type or field it could not name) produced a
     placeholder Lean cannot elaborate; the caller prints the group as holes instead. The error
     itself is already reported. *)
  let reported = List.length !Errors.error_list > errors_before in
  if ok && not (strict && reported) then Some (Buffer.contents buf) else None

(** Replay rendered text into [fmt]. [fmt] is in the file's vertical box at
    indentation 0, so a break there is a newline at column 0: the lines come out
    exactly as rendered, and [fmt] keeps its own box state. *)
let replay (fmt : Format.formatter) (text : string) : unit =
  List.iteri
    (fun i line ->
      if i > 0 then Format.pp_print_break fmt 0 0;
      Format.pp_print_string fmt line)
    (String.split_on_char '\n' text)

(** Print one declaration group, all or nothing.

    Printing straight to the file's formatter and swallowing a [CFailure] left
    whatever the group had printed so far -- half a body, a [lift (] with no
    argument -- and the boxes it had opened. Every later declaration was then
    printed inside those boxes, drifting right until Lean's column-sensitive
    parser rejected them: in one crate, 67 failed bodies cost 700 parse errors
    over the following 130,000 lines.

    A group that fails is printed again by [hole]: its functions with their
    signatures and a [sorry] body, so a caller still names something and the gap
    is counted as a [sorry] rather than as an unknown identifier at every use.
    If that fails too, a comment names the group. The failure itself was
    reported when [CFailure] was raised. *)
let export_decl_group_isolated (fmt : Format.formatter)
    ~(export : Format.formatter -> declaration_group -> unit)
    ~(hole : Format.formatter -> declaration_group -> unit)
    ~(describe : declaration_group -> string) (g : declaration_group) : unit =
  if Config.backend () <> Lean then
    (* The Coq, F* and HOL4 printers close boxes they did not open (an empty record followed by
       its [Arguments], for one), so a group printed in a box of its own loses its line breaks.
       They keep printing straight to the file, as before. *)
    try export fmt g with CFailure _ -> ()
  else
    let strict =
      match g with
      | FunGroup _ -> true
      | _ -> false
    in
    match render_isolated ~strict fmt (fun gfmt -> export gfmt g) with
    | Some text -> replay fmt text
    | None -> (
        Errors.printing_holes := true;
        let holed =
          Fun.protect
            ~finally:(fun () -> Errors.printing_holes := false)
            (fun () -> render_isolated fmt (fun gfmt -> hole gfmt g))
        in
        match holed with
        | Some text -> replay fmt text
        | None ->
            [%warn_opt_span] None
              ("No hole form for " ^ describe g
             ^ ": it is left out, and the error that made it fail is reported \
                above");
            Format.pp_print_break fmt 0 0;
            Format.pp_print_string fmt
              ("/- aeneas: could not extract " ^ describe g
             ^ "; see the errors reported above. -/");
            Format.pp_print_break fmt 0 0)

(** A generic utility to generate the extracted definitions: as we may want to
    split the definitions between different files (or not), we can control what
    is precisely extracted. *)
let extract_definitions (fmt : Format.formatter) (config : gen_config)
    (ctx : gen_ctx) : unit =
  (* Export the definition groups to the file, in the proper order.
     - [extract_decl]: extract the type declaration (if not filtered)
     - [extract_extra_info]: extra the extra type information (e.g.,
       the [Arguments] information in Coq).
  *)
  (* [fmt] is a parameter, not the enclosing one: each group is printed into its own formatter
     first (see the loop at the end), so a group that fails half-way leaves nothing behind. *)
  (* A trait in a recursive trait-declaration group has no Lean form. serde's traits are the case
     that matters: [Serialize::serialize] takes a [Serializer], whose methods take a [Serialize],
     and the [de] side cycles through [Deserializer], [Visitor] and [MapAccess]. Each trait takes
     the next as a function argument, a negative occurrence the kernel rejects in any encoding, so
     the [mutual] block of structures failed, and every later mention of the traits was an unknown
     identifier (44 + 44 + 25 + 24 + 18 + 17 in ferrosa-graph alone).

     Each such trait is emitted instead as a type former with a [sorry] body and the same
     parameters, under its doc comment; an implementation of one as [sorry] of its type; and a
     declaration that names one directly (a derived [serialize], a default method of the trait)
     as its signature with a [sorry] body, because its body projects methods out of a type that
     has none. The code elaborates and each gap is counted as a [sorry] where it is. *)
  let holed_traits : TraitDeclId.Set.t =
    if Config.backend () <> Lean then TraitDeclId.Set.empty
    else
      List.fold_left
        (fun acc (dg : declaration_group) ->
          match dg with
          | TraitDeclGroup (RecGroup ids) ->
              (* A trait whose translation failed is not in [trans_trait_decls]; the boundary
                 code above already emits it as a hole if it is used. *)
              List.fold_left
                (fun acc id ->
                  if
                    TraitDeclId.Map.mem id ctx.trans_trait_decls
                    && not (trait_decl_is_builtin ctx id)
                  then TraitDeclId.Set.add id acc
                  else acc)
                acc ids
          | _ -> acc)
        TraitDeclId.Set.empty
        (Option.get ctx.crate.declarations)
  in
  let holed_users : LlbcAstUtils.AnyDeclIdSet.t =
    TraitDeclId.Set.fold
      (fun id acc ->
        match
          LlbcAstUtils.AnyDeclIdMap.find_opt (IdTraitDecl id)
            ctx.trans_ctx.graph_of_uses.graph
        with
        | None -> acc
        | Some users ->
            Deps.ItemInfoSet.fold
              (fun (user : Deps.item_info) acc ->
                LlbcAstUtils.AnyDeclIdSet.add user.id acc)
              users acc)
      holed_traits LlbcAstUtils.AnyDeclIdSet.empty
  in
  if not (TraitDeclId.Set.is_empty holed_traits) then
    [%warn_opt_span] None
      ("Recursive trait declarations have no Lean form; extracting "
      ^ string_of_int (TraitDeclId.Set.cardinal holed_traits)
      ^ " as holes, and "
      ^ string_of_int (LlbcAstUtils.AnyDeclIdSet.cardinal holed_users)
      ^ " declarations that use them with sorry bodies or values");
  let uses_holed_trait id : bool =
    LlbcAstUtils.AnyDeclIdSet.mem id holed_users
  in
  let as_hole (pf : pure_fun_translation) : pure_fun_translation =
    { f = { pf.f with body = None }; loops = []; bodies = [] }
  in
  let hole_if_uses_holed (pf : pure_fun_translation) : pure_fun_translation =
    if uses_holed_trait (IdFun pf.f.def_id) then as_hole pf else pf
  in
  let impl_is_holed (id : trait_impl_id) : bool =
    uses_holed_trait (IdTraitImpl id)
    ||
    match TraitImplId.Map.find_opt id ctx.trans_trait_impls with
    | Some impl ->
        TraitDeclId.Set.mem impl.impl_trait.trait_decl_id holed_traits
    | None -> false
  in
  let export_decl_group (fmt : Format.formatter) (dg : declaration_group) : unit
      =
    let export_functions_group pfs =
      export_functions_group fmt config ctx (List.map hole_if_uses_holed pfs)
    in
    let export_global = export_global fmt config ctx in
    let export_types_group = export_types_group fmt config ctx in
    let export_trait_decl_group id =
      export_trait_decl fmt config ctx id true false
    in
    let export_trait_decl_group_extra_info id =
      export_trait_decl fmt config ctx id false true
    in
    let export_trait_impl ~is_rec id =
      export_trait_impl ~hole:(impl_is_holed id) fmt config ctx ~is_rec id
    in
    match dg with
    | TypeGroup (NonRecGroup id) ->
        if config.extract_types then export_types_group false [ id ]
    | TypeGroup (RecGroup ids) ->
        if config.extract_types then export_types_group true ids
    | FunGroup (NonRecGroup id) -> (
        (* Lookup - the translated function may not be in the map if we had
           to ignore it because of errors *)
        let pure_fun = ExtractBase.ctx_lookup_fun_decl_info ctx id in
        (* Special case: we skip trait method *declarations* (we will
           extract their type directly in the records we generate for
           the trait declarations themselves, there is no point in having
           separate type definitions) *)
        match pure_fun with
        | Some pure_fun -> (
            match pure_fun.f.Pure.src with
            (* Global initializers are translated along with the global definition *)
            | _ when pure_fun.f.is_global_decl_body -> ()
            | _ ->
                (* Translate *)
                export_functions_group [ pure_fun ])
        | None -> ())
    | FunGroup (RecGroup ids) ->
        (* General case of mutually recursive functions *)
        (* Lookup *)
        let pure_funs =
          List.filter_map
            (fun id -> ExtractBase.ctx_lookup_fun_decl_info ctx id)
            ids
        in
        if List.exists (fun pf -> pf.f.is_global_decl_body) pure_funs then
          [%craise_opt_span] None "Mutually recursive globals are not supported"
        else (* Translate *)
          export_functions_group pure_funs
    | GlobalGroup (NonRecGroup id) ->
        (* The globals without initializers are constants which we inline *)
        let global =
          GlobalDeclId.Map.find id ctx.trans_ctx.crate.global_decls
        in
        if Option.is_some (Charon.GAstUtils.init_fun_id_of_global global) then
          export_global id
    | GlobalGroup (RecGroup _ids) ->
        [%craise_opt_span] None "Mutually recursive globals are not supported"
    | TraitDeclGroup (RecGroup ids) when Config.backend () = Lean ->
        (* See [holed_traits]: the translated, non-builtin members become holes. *)
        if config.extract_trait_decls && config.extract_transparent then
          List.iter
            (fun id ->
              if TraitDeclId.Set.mem id holed_traits then
                export_trait_decl ~hole:true fmt config ctx id true false)
            ids
    | TraitDeclGroup (RecGroup ids) ->
        (* Only print the warning if we actually extract the group *)
        let extract =
          config.extract_trait_decls && config.extract_transparent
        in
        if extract then
          (* Lookup the trait decls to print a nice error message *)
          let to_string (id : trait_decl_id) : string =
            match TraitDeclId.Map.find_opt id ctx.trans_trait_decls with
            | None ->
                "unknown trait (lookup failed, probably because of a previous \
                 error"
            | Some d ->
                "'"
                ^ name_to_string ctx.trans_ctx d.item_meta.name
                ^ "', source: "
                ^ Errors.raw_span_to_string d.item_meta.span
          in
          let decls = List.map to_string ids in
          if not (List.for_all (trait_decl_is_builtin ctx) ids) then (
            if List.length decls = 1 then
              [%warn_opt_span] None
                ("Recursive trait declarations are not supported; the \
                  following recursive trait is going to be extracted but its \
                  model will not type-check:\n" ^ String.concat "\n" decls)
            else
              [%warn_opt_span] None
                ("Mutually recursive trait declarations are not supported; the \
                  following group of mutually recursive traits is going to be \
                  extracted but their model will not type-check:\n"
               ^ String.concat "\n" decls);
            (* We still extract something so that the user can look at it and
             eventually fix it *)
            List.iter (fun id -> export_trait_decl_group id) ids;
            (* Extra info is not part of the recursive group, so it goes after the block. *)
            List.iter (fun id -> export_trait_decl_group_extra_info id) ids)
    | TraitDeclGroup (NonRecGroup id) ->
        (* TODO: update to extract groups *)
        if config.extract_trait_decls && config.extract_transparent then (
          export_trait_decl_group id;
          export_trait_decl_group_extra_info id)
    | TraitImplGroup (NonRecGroup id) ->
        if config.extract_trait_impls && config.extract_transparent then
          export_trait_impl ~is_rec:false id
    | TraitImplGroup (RecGroup ids) ->
        (* Only print the warning if we extract the impl group *)
        let extract =
          config.extract_trait_impls && config.extract_transparent
        in
        if extract then
          (* Lookup the trait impls to print a nice error message *)
          let to_string (id : trait_impl_id) : string =
            match TraitImplId.Map.find_opt id ctx.trans_trait_impls with
            | None ->
                "unknown trait (lookup failed, probably because of a previous \
                 error"
            | Some d ->
                "'"
                ^ name_to_string ctx.trans_ctx d.item_meta.name
                ^ "', source: "
                ^ Errors.raw_span_to_string d.item_meta.span
          in
          let decls = List.map to_string ids in
          if not (List.for_all (trait_impl_is_builtin ctx) ids) then (
            (* We actually have a special elaboration in Lean that allows us
               to support recursive trait impls *)
            if List.length decls = 1 then
              if Config.backend () = Lean then ()
              else
                [%warn_opt_span] None
                  ("Recursive trait implementations are not supported; the \
                    following recursive impl is going to be extracted but its \
                    model will not type-check:\n" ^ String.concat "\n" decls)
            else
              [%warn_opt_span] None
                ("Mutually recursive trait implementations are not supported; \
                  the following group of mutually recursive impls is going to \
                  be extracted but their model will not type-check:\n"
               ^ String.concat "\n" decls);
            (* We still extract something so that the user can look at it and
               eventually fix it *)
            (* TODO: update to extract groups *)
            (* We mark the definition as recursive only if the group is a
               singleton and we extract for Lean: Lean's special elaboration
               doesn't work for mutually recursive impls. *)
            let is_rec = List.length decls = 1 && Config.backend () = Lean in
            List.iter (fun id -> export_trait_impl ~is_rec id) ids)
    | MixedGroup _ ->
        [%craise_opt_span] None
          "Mixed-recursive declaration groups are not supported"
  in

  (* A trait declaration the crate carries but does not translate is in no declaration group, so it is
     never printed: a reference to it then names nothing and the file cannot elaborate. Emit it at the
     boundary as a type former whose body is a hole — a hole rather than an axiom, so a model can
     replace it and a completeness check can count it.

     Two conditions keep this from doing more harm than good. A trait the Lean library already models
     ([core.clone.Clone], [core.marker.Copy], ...) must not be redeclared here: it is builtin, and
     emitting it would shadow a real model. And the text goes through the same box/break sequence as a
     declaration, because printing onto the formatter by hand desynchronises it and silently drops the
     blank lines between every later declaration. *)
  if config.extract_types && config.extract_trait_decls then (
    let builtin_traits = ExtractBuiltin.mk_builtin_trait_decls_map () in
    (* Rust declarations behind a builtin model are not emitted. In particular,
       their unused trait methods must not pull opaque traits into this file.
       Keep fallback declarations only when a local item reaches them without
       crossing such a model boundary. *)
    let builtin_types = ExtractBuiltin.builtin_types_map () in
    let builtin_funs = ExtractBuiltin.builtin_funs_map () in
    let builtin_impls = ExtractBuiltin.builtin_trait_impls_map () in
    let is_builtin id =
      let matches name map =
        Option.is_some (match_name_find_opt ctx.trans_ctx name map)
      in
      match id with
      | IdType id ->
          Option.fold ~none:false
            ~some:(fun (d : Types.type_decl) ->
              matches d.item_meta.name builtin_types)
            (TypeDeclId.Map.find_opt id ctx.crate.type_decls)
      | IdFun id ->
          Option.fold ~none:false
            ~some:(fun (d : LlbcAst.fun_decl) ->
              matches d.item_meta.name builtin_funs)
            (FunDeclId.Map.find_opt id ctx.crate.fun_decls)
      | IdTraitDecl id ->
          Option.fold ~none:false
            ~some:(fun (d : LlbcAst.trait_decl) ->
              matches d.item_meta.name builtin_traits)
            (TraitDeclId.Map.find_opt id ctx.crate.trait_decls)
      | IdTraitImpl id ->
          Option.fold ~none:false
            ~some:(fun (d : LlbcAst.trait_impl) ->
              Option.fold ~none:false
                ~some:(fun (trait : LlbcAst.trait_decl) ->
                  Option.is_some
                    (match_name_with_generics_find_opt ctx.trans_ctx
                       trait.item_meta.name d.impl_trait.generics builtin_impls))
                (TraitDeclId.Map.find_opt d.impl_trait.id ctx.crate.trait_decls))
            (TraitImplId.Map.find_opt id ctx.crate.trait_impls)
      | IdGlobal _ -> false
    in
    let graph = ctx.trans_ctx.graph_of_uses in
    let graph =
      {
        graph with
        graph =
          LlbcAstUtils.AnyDeclIdMap.map
            (Deps.ItemInfoSet.filter (fun (user : Deps.item_info) ->
                 not (is_builtin user.id)))
            graph.graph;
      }
    in
    let is_used id =
      LlbcAstUtils.AnyDeclIdSet.mem id graph.locals
      || not (Deps.ItemInfoSet.is_empty (Deps.compute_local_uses graph [ id ]))
    in
    TypeDeclId.Map.iter
      (fun (id : TypeDeclId.id) (def : Types.type_decl) ->
        if
          (* The hole is Lean syntax; the other backends keep the placeholder. *)
          Config.backend () = Lean
          && (not (Pure.TypeDeclId.Map.mem id ctx.trans_types))
          && ExtractBase.IdMap.mem (TypeId (TAdtId id))
               ctx.names_maps.names_map.id_to_name
          && is_used (IdType id)
          && match_name_find_opt ctx.trans_ctx def.item_meta.name builtin_types
             = None
        then (
          let name =
            ExtractBase.ctx_get (Some def.item_meta.span) (TypeId (TAdtId id))
              ctx
          in
          if def.generics.const_generics <> [] then
            (* Not silent: its uses stay unknown identifiers, and this says why. *)
            [%warn_opt_span] None
              ("No hole emitted for the type " ^ name
             ^ ": it has const generic parameters")
          else
            let binders =
              List.mapi
                (fun i _ -> Printf.sprintf " (T%d : Type)" i)
                def.generics.types
            in
            (* The doc comment names the Rust item and its span, as for any declaration: the
                   gap inventory matches a hole to the old pin's translation error by that span. *)
            ExtractTypes.extract_comment_with_span ctx fmt
              [
                "["
                ^ name_to_string ctx.trans_ctx def.item_meta.name
                ^ "]: not translated, a hole";
              ]
              None def.item_meta.span;
            Format.pp_print_break fmt 0 0;
            Format.pp_open_hvbox fmt 0;
            Format.pp_print_string fmt
              ("def " ^ name ^ String.concat "" binders ^ " : Type := sorry");
            Format.pp_close_box fmt ();
            Format.pp_print_break fmt 0 0))
      ctx.crate.type_decls;

    TraitDeclId.Map.iter
      (fun (id : TraitDeclId.id) (def : LlbcAst.trait_decl) ->
        if
          (not (Pure.TraitDeclId.Map.mem id ctx.trans_trait_decls))
          && is_used (IdTraitDecl id)
          && match_name_find_opt ctx.trans_ctx def.item_meta.name builtin_traits
             = None
        then
          try
            let binder i _ =
              Printf.sprintf "(%s : Type _)"
                (if i = 0 then "Self" else "T" ^ string_of_int i)
            in
            let binder_str =
              match def.generics.types with
              | [] -> "(Self : Type _)"
              | params -> String.concat " " (List.mapi binder params)
            in
            Format.pp_open_hvbox fmt 0;
            Format.pp_print_string fmt "def ";
            Format.pp_print_string fmt
              (ExtractBase.ctx_get (Some def.item_meta.span) (TraitDeclId id)
                 ctx);
            Format.pp_print_string fmt (" " ^ binder_str ^ " : Type := sorry");
            Format.pp_close_box fmt ();
            Format.pp_print_break fmt 0 0
          with CFailure _ -> ())
      ctx.crate.trait_decls;

    (* The same for an impl whose trait is not translated: its methods are emitted, but the instance
     value that call sites pass has no declaration. Emit it as a hole of the trait applied to the
     impl's own type arguments, which are already printable from the LLBC impl. *)
    let builtin_traits = ExtractBuiltin.mk_builtin_trait_decls_map () in
    TraitImplId.Map.iter
      (fun (id : TraitImplId.id) (def : LlbcAst.trait_impl) ->
        let trait_id = def.impl_trait.id in
        if
          (not (Pure.TraitDeclId.Map.mem trait_id ctx.trans_trait_decls))
          && is_used (IdTraitImpl id)
          && TraitDeclId.Map.mem trait_id ctx.crate.trait_decls
          && match_name_find_opt ctx.trans_ctx
               (TraitDeclId.Map.find trait_id ctx.crate.trait_decls).item_meta
                 .name builtin_traits
             = None
        then
          try
            let trait_name =
              ExtractBase.ctx_get None (TraitDeclId trait_id) ctx
            in
            let types, consts =
              ExtractBase.llbc_generic_args_to_strings ctx
                def.impl_trait.generics
            in
            let impl_name =
              ExtractBase.ctx_compute_trait_impl_name_raw ctx id
            in
            (* The LLBC printer renders Rust syntax (`&'b str`), which is not a Lean type. When an
             argument is not printable, fall back to the self type carried by the impl's own name:
             aeneas builds it as `<self type>.Insts.<trait>`. Sound only with one type argument and
             no const generic; anything else is left for a later pass. *)
            let lean_safe s =
              String.for_all
                (function
                  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '.' | '_' | '(' | ')'
                    -> true
                  | _ -> false)
                s
            in
            let args = types @ consts in
            let args =
              if List.for_all lean_safe args then Some args
              else if List.length types = 1 && consts = [] then
                match String.index_opt impl_name '.' with
                | Some i
                  when String.starts_with ~prefix:".Insts."
                         (String.sub impl_name i (String.length impl_name - i))
                  -> Some [ String.sub impl_name 0 i ]
                | _ -> None
              else None
            in
            match args with
            | None ->
                (* Not silent: every use of the instance is then an unknown identifier, and this
                   line says why. *)
                [%warn_opt_span] None
                  ("No hole emitted for the instance " ^ impl_name
                 ^ ": its trait arguments have no Lean spelling, so every use \
                    of it is an unknown identifier")
            | Some args ->
                Format.pp_open_hvbox fmt 0;
                Format.pp_print_string fmt
                  ("def " ^ impl_name ^ " : " ^ trait_name);
                List.iter (fun a -> Format.pp_print_string fmt (" " ^ a)) args;
                Format.pp_print_string fmt " := sorry";
                Format.pp_close_box fmt ();
                Format.pp_print_break fmt 0 0
          with CFailure _ -> ())
      ctx.crate.trait_impls);

  (* The declaration groups are the body of the file. This loop must stay outside the branches
     above: [split-files] turns [extract_types] and [extract_trait_decls] off for the functions
     file, so nesting it under those flags emitted an empty [Funs.lean] -- a model with no
     definitions, and every proof about it then failed on an unknown constant. *)
  (* A function group that failed is printed again as holes: the signatures, with [sorry] bodies
     and none of the loop or body helpers the real body would have used. *)
  let export_decl_group_hole (fmt : Format.formatter) (dg : declaration_group) :
      unit =
    let funs ids =
      List.filter_map
        (fun id -> ExtractBase.ctx_lookup_fun_decl_info ctx id)
        ids
      |> List.filter (fun (pf : pure_fun_translation) ->
             not pf.f.is_global_decl_body)
    in
    match dg with
    | FunGroup (NonRecGroup id) ->
        export_functions_group fmt config ctx (List.map as_hole (funs [ id ]))
    | FunGroup (RecGroup ids) ->
        export_functions_group fmt config ctx (List.map as_hole (funs ids))
    | MixedGroup g ->
        (* Functions mutually recursive with trait implementations (a [Debug] impl for a recursive
           type calls itself through the impl). With the functions as holes the recursion is gone:
           the holes come first, then the implementations that name them. A group that also holds
           a type, a trait declaration or a global has no such form. *)
        let ids = Charon.GAstUtils.g_declaration_group_to_list g in
        let fun_ids, impl_ids =
          List.fold_right
            (fun id (fs, is) ->
              match id with
              | IdFun id -> (id :: fs, is)
              | IdTraitImpl id -> (fs, id :: is)
              | _ ->
                  [%craise_opt_span] None
                    "a mixed group with a type, trait declaration or global \
                     has no hole form")
            ids ([], [])
        in
        List.iter
          (fun pf -> export_functions_group fmt config ctx [ as_hole pf ])
          (funs fun_ids);
        (* Each implementation on its own: the [FnMut]/[FnOnce] implementations of a function
           item that takes a reference cannot be printed (a higher-ranked lifetime), and one of
           them used to take the function holes down with it. *)
        (* Parents first: the [FnMut] instance names the [FnOnce] instance of the same function
           item in its [FnOnceInst] field, and Charon lists them in either order. *)
        let parents (id : TraitImplId.id) : TraitImplId.id list =
          match TraitImplId.Map.find_opt id ctx.crate.trait_impls with
          | None -> []
          | Some impl ->
              List.filter_map
                (fun (r : poly_trait_ref) ->
                  match r.binder_value.kind with
                  | TraitImpl { id = p; _ } when List.mem p impl_ids && p <> id
                    -> Some p
                  | _ -> None)
                impl.implied_trait_refs
        in
        let rec order (fuel : int) (placed : TraitImplId.id list)
            (rest : TraitImplId.id list) : TraitImplId.id list =
          let ready, waiting =
            List.partition
              (fun id -> List.for_all (fun p -> List.mem p placed) (parents id))
              rest
          in
          if waiting = [] || fuel = 0 || ready = [] then
            (* A cycle (or nothing left): the rest in Charon's order. *)
            placed @ ready @ waiting
          else order (fuel - 1) (placed @ ready) waiting
        in
        let impl_ids = order (List.length impl_ids) [] impl_ids in
        if config.extract_trait_impls && config.extract_transparent then
          List.iter
            (fun id ->
              match
                render_isolated fmt (fun gfmt ->
                    export_trait_impl ~hole:(impl_is_holed id) gfmt config ctx
                      ~is_rec:false id)
              with
              | Some text -> replay fmt text
              | None ->
                  let name =
                    match TraitImplId.Map.find_opt id ctx.crate.trait_impls with
                    | Some d -> name_to_string ctx.trans_ctx d.item_meta.name
                    | None -> TraitImplId.to_string id
                  in
                  [%warn_opt_span] None
                    ("Skipping the trait implementation '" ^ name
                   ^ "' of a mixed group: it has no form, even as a hole, so a \
                      use of it is an unknown identifier"))
            impl_ids
    | _ -> [%craise_opt_span] None "no hole form for this declaration group"
  in
  let describe (dg : declaration_group) : string =
    let fun_names ids =
      List.filter_map
        (fun id -> ExtractBase.ctx_lookup_fun_decl_info ctx id)
        ids
      |> List.map (fun (pf : pure_fun_translation) ->
             name_to_string ctx.trans_ctx pf.f.item_meta.name)
      |> String.concat ", "
    in
    match dg with
    | FunGroup (NonRecGroup id) -> "function " ^ fun_names [ id ]
    | FunGroup (RecGroup ids) -> "functions " ^ fun_names ids
    | TypeGroup _ -> "a type declaration group"
    | GlobalGroup _ -> "a global"
    | TraitDeclGroup g ->
        "trait declarations "
        ^ String.concat ", "
            (List.map
               (fun id ->
                 match TraitDeclId.Map.find_opt id ctx.crate.trait_decls with
                 | Some d -> name_to_string ctx.trans_ctx d.item_meta.name
                 | None -> TraitDeclId.to_string id)
               (Charon.GAstUtils.g_declaration_group_to_list g))
    | TraitImplGroup g ->
        "trait implementations "
        ^ String.concat ", "
            (List.map
               (fun id ->
                 match TraitImplId.Map.find_opt id ctx.crate.trait_impls with
                 | Some d -> name_to_string ctx.trans_ctx d.item_meta.name
                 | None -> TraitImplId.to_string id)
               (Charon.GAstUtils.g_declaration_group_to_list g))
    | MixedGroup _ -> "a mixed declaration group"
  in
  (* A method of a derived impl on a recursive type ([Debug], [Clone] or [PartialEq] on an AST
     enum) passes its own impl to the container's impl ([Vec<T>: Debug] built from [T: Debug]).
     Charon does not put the method and the impl in one group, so the method came out first and
     named an instance not yet declared ("Unknown constant ...Insts.CoreFmtDebug"), or one Charon
     left out of every group ("Could not find: trait_impl_id"). In Lean such a group is printed
     as holes: the impl, when it comes, names them, and nothing names an undeclared instance. *)
  let declarations = Option.get ctx.crate.declarations in
  let impl_position : int TraitImplId.Map.t =
    List.fold_left
      (fun (acc, i) (dg : declaration_group) ->
        match dg with
        | TraitImplGroup g ->
            ( List.fold_left
                (fun acc id -> TraitImplId.Map.add id i acc)
                acc
                (Charon.GAstUtils.g_declaration_group_to_list g),
              i + 1 )
        | _ -> (acc, i + 1))
      (TraitImplId.Map.empty, 0) declarations
    |> fst
  in
  let impls_named_by (pf : pure_fun_translation) : TraitImplId.Set.t =
    let found = ref TraitImplId.Set.empty in
    let visitor =
      object
        inherit [_] Pure.iter_expr

        method! visit_trait_impl_id _ id =
          found := TraitImplId.Set.add id !found
      end
    in
    List.iter
      (fun (f : Pure.fun_decl) ->
        Option.iter
          (fun (b : Pure.fun_body) -> visitor#visit_texpr () b.body)
          f.body)
      (pf.f :: pf.loops);
    !found
  in
  let names_own_impl_early (position : int) (ids : FunDeclId.id list) :
      string option =
    let funs = List.filter_map (ExtractBase.ctx_lookup_fun_decl_info ctx) ids in
    let named =
      List.fold_left
        (fun acc pf -> TraitImplId.Set.union acc (impls_named_by pf))
        TraitImplId.Set.empty funs
    in
    TraitImplId.Set.to_list named
    |> List.find_map (fun impl_id ->
           match TraitImplId.Map.find_opt impl_id ctx.crate.trait_impls with
           | None -> None
           | Some (impl : LlbcAst.trait_impl) ->
               let own =
                 TraitMethodId.Map.exists
                   (fun _ (b : fun_decl_ref binder) ->
                     List.mem b.binder_value.id ids)
                   impl.methods
               in
               let later =
                 match TraitImplId.Map.find_opt impl_id impl_position with
                 | None -> true
                 | Some p -> p > position
               in
               if own && later then
                 Some (name_to_string ctx.trans_ctx impl.item_meta.name)
               else None)
  in
  List.iteri
    (fun position (dg : declaration_group) ->
      let early =
        if Config.backend () <> Lean then None
        else
          match dg with
          | FunGroup (NonRecGroup id) -> names_own_impl_early position [ id ]
          | FunGroup (RecGroup ids) -> names_own_impl_early position ids
          | _ -> None
      in
      match early with
      | None ->
          export_decl_group_isolated fmt ~export:export_decl_group
            ~hole:export_decl_group_hole ~describe dg
      | Some impl_name ->
          [%warn_opt_span] None
            ("Printing " ^ describe dg
           ^ " as holes: its body names its own impl '" ^ impl_name
           ^ "', which is declared later or in no group");
          export_decl_group_isolated fmt ~export:export_decl_group_hole
            ~hole:export_decl_group_hole ~describe dg)
    declarations

type extract_file_info = {
  filename : string;
  namespace : string;
  in_namespace : bool;
  open_namespace : bool;
  crate_name : string;
  rust_module_name : string;
  module_name : string;
  custom_msg : string;
  custom_imports : string list;
  custom_includes : string list;
  noncomputable : bool;
      (** If [true] we insert a [noncomputable section] instruction at the top
          of the file *)
}

let extract_file (config : gen_config) (ctx : gen_ctx) (fi : extract_file_info)
    : unit =
  (* Open the file and create the formatter *)
  let out = open_out fi.filename in
  let fmt = Format.formatter_of_out_channel out in
  FormatCompat.use_byte_width fmt;

  (* Tell EmitJson file/namespace for the upcoming declarations. *)
  EmitJson.begin_file_if_enabled ~filename:fi.filename ~namespace:fi.namespace
    ~in_namespace:fi.in_namespace;

  (* Print the headers.
   * Note that we don't use the OCaml formatter for purpose: we want to control
   * line insertion (we have to make sure that some instructions like [open MODULE]
   * are printed on one line!).
   * This is ok as long as we end up with a line break, so that the formatter's
   * internal count is consistent with the state of the file.
   *)
  (* Create the header *)
  (match Config.backend () with
  | Lean ->
      Printf.fprintf out "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n";
      Printf.fprintf out "-- [%s]%s\n" fi.rust_module_name fi.custom_msg;
      if !Config.use_lean_modules then Printf.fprintf out "module\n"
  | Coq | FStar | HOL4 ->
      Printf.fprintf out
        "(** THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS *)\n";
      Printf.fprintf out "(** [%s]%s *)\n" fi.rust_module_name fi.custom_msg);
  (* Generate the imports *)
  (match Config.backend () with
  | FStar ->
      Printf.fprintf out "module %s\n" fi.module_name;
      Printf.fprintf out "open Primitives\n";
      (* Add the custom imports *)
      List.iter (fun m -> Printf.fprintf out "open %s\n" m) fi.custom_imports;
      (* Add the custom includes *)
      List.iter
        (fun m -> Printf.fprintf out "include %s\n" m)
        fi.custom_includes;
      (* Z3 options - note that we use fuel 1 because it its useful for the decrease clauses *)
      Printf.fprintf out "\n#set-options \"--z3rlimit 50 --fuel 1 --ifuel 1\"\n"
  | Coq ->
      Printf.fprintf out "Require Import Primitives.\n";
      Printf.fprintf out "Import Primitives.\n";
      Printf.fprintf out "Require Import Coq.ZArith.ZArith.\n";
      Printf.fprintf out "Require Import List.\n";
      Printf.fprintf out "Import ListNotations.\n";
      Printf.fprintf out "Local Open Scope Primitives_scope.\n";

      (* Add the custom imports *)
      List.iter
        (fun m -> Printf.fprintf out "Require Import %s.\n" m)
        fi.custom_imports;
      (* Add the custom includes *)
      List.iter
        (fun m ->
          (* TODO: I don't really understand how the "Require Export",
             "Require Import", "Include" work.
             I used to have:
             {[
               Require Export %s.
               Import %s.
             ]}

             I now have:
             {[
               Require Import %s.
               Include %s.
             ]}
          *)
          Printf.fprintf out "Require Import %s.\n" m;
          Printf.fprintf out "Include %s.\n" m)
        fi.custom_includes;
      Printf.fprintf out "Module %s.\n" fi.module_name
  | Lean ->
      let import_kw =
        if !Config.use_lean_modules then "public import" else "import"
      in
      Printf.fprintf out "%s Aeneas\n" import_kw;
      (* Add the custom imports *)
      List.iter
        (fun m -> Printf.fprintf out "%s %s\n" import_kw m)
        fi.custom_imports;
      (* Add the custom includes *)
      List.iter
        (fun m -> Printf.fprintf out "%s %s\n" import_kw m)
        fi.custom_includes;
      if !Config.use_lean_modules then
        Printf.fprintf out "@[expose] public section\n";
      (* Always open the Primitives namespace *)
      Printf.fprintf out "open Aeneas Aeneas.Std Result ControlFlow Error\n";
      (* Silence the linters which would fire on generated code. *)
      List.iter
        (fun option -> Printf.fprintf out "set_option %s false\n" option)
        [
          "linter.dupNamespace";
          "linter.hashCommand";
          "linter.unusedVariables";
          "linter.style.whitespace";
          "linter.style.setOption";
          "linter.style.longLine";
          "linter.internalConstructors";
        ];
      (* Max heart beats *)
      Printf.fprintf out
        "\n\
         /- You can set the `maxHeartbeats` value with the `-max-heartbeats` \
         CLI option -/\n";
      Printf.fprintf out "set_option maxHeartbeats %d\n" !Config.max_heartbeats;
      (* Max rec depth *)
      Printf.fprintf out
        "\n\
         /- You can set the `maxRecDepth` value with the `-max-recdepth` CLI \
         option -/\n";
      Printf.fprintf out "set_option maxRecDepth %d\n" !Config.max_recdepth;
      (* Declare the definitions as noncomputable unless the user asked for computable output.
         Whether a definition elaborates as computable cannot be decided from the crate's opaque
         declarations alone: translating a match on a Prop-inductive introduces a [ctorElim],
         which makes an otherwise computable definition noncomputable by itself. *)
      if fi.noncomputable then
        Printf.fprintf out
          "\n\
           /- You can remove the following line by using the CLI option \
           `-all-computable`: -/\n\
           noncomputable section\n";
      (* If we are inside the namespace: declare it *)
      if fi.in_namespace then Printf.fprintf out "\nnamespace %s\n" fi.namespace;
      (* We might need to open the namespace *)
      if fi.open_namespace then Printf.fprintf out "open %s\n" fi.namespace
  | HOL4 ->
      Printf.fprintf out "open primitivesLib divDefLib\n";
      (* Add the custom imports and includes *)
      let imports = fi.custom_imports @ fi.custom_includes in
      (* The imports are a list of module names: we need to add a "Theory" suffix *)
      let imports = List.map (fun s -> s ^ "Theory") imports in
      if imports <> [] then
        let imports = String.concat " " imports in
        Printf.fprintf out "open %s\n\n" imports
      else Printf.fprintf out "\n";
      (* Initialize the theory *)
      Printf.fprintf out "val _ = new_theory \"%s\"\n\n" fi.module_name);
  (* From now onwards, we use the formatter *)
  (* Set the margin *)
  Format.pp_set_margin fmt 80;

  (* Create a vertical box *)
  Format.pp_open_vbox fmt 0;

  (* Extract the definitions *)
  extract_definitions fmt config ctx;

  (* Close the box and end the formatting *)
  Format.pp_close_box fmt ();
  Format.pp_print_newline fmt ();

  (* Close the module *)
  (match Config.backend () with
  | FStar -> ()
  | Lean ->
      if fi.in_namespace then Printf.fprintf out "end %s\n" fi.namespace;
      (* The section opened in the header must be closed, and after the namespace. *)
      if fi.noncomputable then Printf.fprintf out "end\n"
  | HOL4 -> Printf.fprintf out "val _ = export_theory ()\n"
  | Coq -> Printf.fprintf out "End %s.\n" fi.module_name);

  (* Some logging *)
  if !Errors.error_list <> [] then
    log#linfo
      (lazy
        ("Generated the partial file (because of "
        ^ string_of_int (List.length !Errors.error_list)
        ^ " errors, including "
        ^ string_of_int (Errors.FileLineMap.cardinal !Errors.unique_errors)
        ^ " unique errors): " ^ fi.filename))
  else log#linfo (lazy ("Generated: " ^ fi.filename));

  (* Flush and close the file *)
  close_out out

let extract_translated_crate (filename : string) (dest_dir : string)
    (subdir : string option) (crate : crate) (trans_ctx : trans_ctx)
    (trans_crate : translated_crate) (extracted_opaque : bool ref) : unit =
  let {
    type_decls = trans_types;
    fun_decls = trans_funs;
    global_decls = trans_globals;
    trait_decls = trans_trait_decls;
    trait_impls = trans_trait_impls;
  } =
    trans_crate
  in
  (* Initialize the names map by registering the keywords used in the
     language, as well as some primitive names ("u32", etc.).
     We insert the names of the local declarations later. *)
  let names_maps = Extract.initialize_names_maps () in

  (* We need to compute which functions are recursive, in order to know
   * whether we should generate a decrease clause or not. *)
  let rec_functions =
    List.map
      (fun trans ->
        let f =
          if trans.f.Pure.signature.fwd_info.effect_info.is_rec then
            [ (trans.f.def_id, None) ]
          else []
        in
        let loops =
          List.map
            (fun (def : Pure.fun_decl) -> [ (def.def_id, def.loop_id) ])
            trans.loops
        in
        f :: loops)
      trans_funs
  in
  let rec_functions : PureUtils.fun_loop_id list =
    List.concat (List.concat rec_functions)
  in
  let rec_functions = PureUtils.FunLoopIdSet.of_list rec_functions in

  (* Put the translated definitions in maps *)
  let trans_types =
    Pure.TypeDeclId.Map.of_list
      (List.map (fun (d : Pure.type_decl) -> (d.def_id, d)) trans_types)
  in
  let trans_funs : pure_fun_translation FunDeclId.Map.t =
    FunDeclId.Map.of_list
      (List.map
         (fun (trans : pure_fun_translation) -> (trans.f.def_id, trans))
         trans_funs)
  in

  (* Put everything in the context *)
  let ctx =
    let trans_globals =
      GlobalDeclId.Map.of_list
        (List.map (fun (d : Pure.global_decl) -> (d.def_id, d)) trans_globals)
    in
    let trans_trait_decls =
      TraitDeclId.Map.of_list
        (List.map
           (fun (d : Pure.trait_decl) -> (d.def_id, d))
           trans_trait_decls)
    in
    let trans_trait_impls =
      TraitImplId.Map.of_list
        (List.map
           (fun (d : Pure.trait_impl) -> (d.def_id, d))
           trans_trait_impls)
    in
    {
      ExtractBase.crate;
      trans_ctx;
      names_maps;
      indent_incr = 2;
      use_dep_ite =
        Config.backend () = Lean && !Config.extract_decreases_clauses;
      trait_decl_id = None (* None by default *);
      trans_trait_decls;
      trans_trait_impls;
      trans_types;
      trans_funs;
      trans_globals;
      functions_with_decreases_clause = rec_functions;
      types_filter_type_args_map = Pure.TypeDeclId.Map.empty;
      funs_filter_type_args_map = Pure.FunDeclId.Map.empty;
      funs_filter_trait_clauses_map = Pure.FunDeclId.Map.empty;
      trait_impls_filter_type_args_map = Pure.TraitImplId.Map.empty;
      trait_impls_filter_trait_clauses_map = Pure.TraitImplId.Map.empty;
      extracted_opaque;
    }
  in
  (* Initialize EmitJson. *)
  EmitJson.init_if_enabled ~dest_dir;

  (* Register unique names for all the top-level types, globals, functions...

     Note that the order in which we generate the names **matter**: we detect
     name classes between ADT methods and ADT fields, and rename the methods
     appropriately.

     For instance, the field and method [len] might clash in the below code:
     {[
       struct Struct { len : usize }

       impl Struct { fn len(&self) -> usize { self.len } }
     ]}

     For this reason, we need to generate names for the types *before* generating
     names for the functions (which include the method definitions). *)
  let ctx =
    List.fold_left
      (fun ctx def ->
        try Extract.extract_type_decl_register_names ctx def
        with CFailure error ->
          (* An exception was raised: ignore it *)
          let name = name_to_string trans_ctx def.item_meta.name in
          let name_pattern =
            try
              name_to_pattern_string (Some def.item_meta.span) trans_ctx
                def.item_meta.name
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%warn_opt_span] error.span
            ("Could not generate names for the type declaration '" ^ name
           ^ " because of previous error\nName pattern: '" ^ name_pattern ^ "'"
           ^ "\nDefinition span: "
            ^ Errors.raw_span_to_string def.item_meta.span
            ^ compute_local_uses_error_message trans_ctx (IdType def.def_id));
          ctx)
      ctx
      (Pure.TypeDeclId.Map.values trans_types)
  in

  let ctx =
    List.fold_left
      (fun ctx (trans : pure_fun_translation) ->
        try
          (* If requested by the user, register termination measures and decreases
             proofs for all the recursive functions *)
          let gen_decr_clause (def : Pure.fun_decl) =
            !Config.extract_decreases_clauses
            && PureUtils.FunLoopIdSet.mem
                 (def.Pure.def_id, def.Pure.loop_id)
                 rec_functions
          in
          (* Register the names. If [trans.f] is a global initializer body,
             [extract_fun_decl_register_names] (via [ctx_add_fun_decl]) skips it
             - the global is registered separately below through
             [extract_global_decl_register_names] - but still registers the
             loops/bodies, which are ordinary auxiliary functions. *)
          Extract.extract_fun_decl_register_names ctx gen_decr_clause trans
        with CFailure error ->
          (* An exception was raised: ignore it *)
          let name = name_to_string trans_ctx trans.f.item_meta.name in
          let name_pattern =
            try
              name_to_pattern_string (Some trans.f.item_meta.span) trans_ctx
                trans.f.item_meta.name
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%warn_opt_span] error.span
            ("Could not generate names for the function declaration '" ^ name
           ^ " because of previous error\nName pattern: '" ^ name_pattern ^ "'"
           ^ "\nDefinition span: "
            ^ Errors.raw_span_to_string trans.f.item_meta.span
            ^ compute_local_uses_error_message trans_ctx (IdFun trans.f.def_id)
            );
          ctx)
      ctx
      (FunDeclId.Map.values trans_funs)
  in

  let ctx =
    List.fold_left
      (fun ctx def ->
        try Extract.extract_global_decl_register_names ctx def
        with CFailure error ->
          (* An exception was raised: ignore it *)
          let name = name_to_string trans_ctx def.item_meta.name in
          let name_pattern =
            try
              name_to_pattern_string (Some def.item_meta.span) trans_ctx
                def.item_meta.name
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%warn_opt_span] error.span
            ("Could not generate names for the global declaration '" ^ name
           ^ " because of previous error\nName pattern: '" ^ name_pattern ^ "'"
           ^ "\nDefinition span: "
            ^ Errors.raw_span_to_string def.item_meta.span
            ^ compute_local_uses_error_message trans_ctx (IdGlobal def.def_id));
          ctx)
      ctx trans_globals
  in

  let ctx =
    List.fold_left
      (fun ctx def ->
        try Extract.extract_trait_decl_register_names ctx def
        with CFailure error ->
          (* An exception was raised: ignore it *)
          let name = name_to_string trans_ctx def.item_meta.name in
          let name_pattern =
            try
              name_to_pattern_string (Some def.item_meta.span) trans_ctx
                def.item_meta.name
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%warn_opt_span] error.span
            ("Could not generate names for the trait declaration '" ^ name
           ^ " because of previous error\nName pattern: '" ^ name_pattern ^ "'"
           ^ "\nDefinition span: "
            ^ Errors.raw_span_to_string def.item_meta.span
            ^ compute_local_uses_error_message trans_ctx
                (IdTraitDecl def.def_id));
          ctx)
      ctx trans_trait_decls
  in

  (* The same for a type declaration that failed to translate (a struct with a [dyn] field, for
     one): its uses would otherwise print "Could not find: type name", which is no declaration.
     The name is registered here and the type is emitted as a hole at the boundary. *)
  let ctx =
    let builtin_types = ExtractBuiltin.builtin_types_map () in
    TypeDeclId.Map.fold
      (fun (id : TypeDeclId.id) (def : Types.type_decl) (ctx : gen_ctx) ->
        (* Only a type that was meant to be translated and failed ([to_extract], not in
           [trans_types]). External ones too: [arrow_schema::error::ArrowError] holds a [dyn]
           field, and a local enum with an [Arrow (ArrowError)] variant then failed as a whole.
           A builtin such as [Box] is never in [to_extract]: its uses are not ADT references. *)
        if
          (not (TypeDeclId.Map.mem id trans_ctx.type_ctx.to_extract))
          || Pure.TypeDeclId.Map.mem id ctx.trans_types
          || match_name_find_opt ctx.trans_ctx def.item_meta.name builtin_types
             <> None
        then ctx
        else
          try
            let name =
              ExtractBase.ctx_compute_type_name def.item_meta ctx
                def.item_meta.name
            in
            ExtractBase.ctx_add def.item_meta.span (TypeId (TAdtId id)) name ctx
          with
          | CFailure _ -> ctx
          | Failure msg ->
              (* Charon's name matcher has no pattern for some names (a tuple in an impl path).
                 Not silent: the type then has no hole, and its uses say "Could not find". *)
              [%warn_opt_span] (Some def.item_meta.span)
                ("No hole name for the untranslated type: " ^ msg);
              ctx)
      trans_ctx.crate.type_decls ctx
  in

  (* A trait declaration the crate carries but does not translate is still reachable: it is the type of
     an instance parameter in an external function's signature, and the prefix of every instance name
     below it. Without a registered name the reference prints a hole, which is not a declaration and
     cannot elaborate. The full registration above starts from the Pure declaration a translated trait
     has, so compute the same name from the LLBC declaration and register only that. *)
  let ctx =
    TraitDeclId.Map.fold
      (fun (id : TraitDeclId.id) (def : LlbcAst.trait_decl) (ctx : gen_ctx) ->
        if Pure.TraitDeclId.Map.mem id ctx.trans_trait_decls then ctx
        else
          try
            let name =
              ExtractBase.ctx_compute_type_name def.item_meta ctx
                def.item_meta.name
            in
            ExtractBase.ctx_add def.item_meta.span (TraitDeclId id) name ctx
          with CFailure _ -> ctx)
      trans_ctx.crate.trait_decls ctx
  in

  let ctx =
    List.fold_left
      (fun ctx def ->
        try Extract.extract_trait_impl_register_names ctx def
        with CFailure error ->
          (* An exception was raised: ignore it *)
          let name = name_to_string trans_ctx def.item_meta.name in
          let name_pattern =
            try
              name_to_pattern_string (Some def.item_meta.span) trans_ctx
                def.item_meta.name
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%warn_opt_span] error.span
            ("Could not generate names for the trait implementation '" ^ name
           ^ " because of previous error\nName pattern: '" ^ name_pattern ^ "'"
           ^ "\nDefinition span: "
            ^ Errors.raw_span_to_string def.item_meta.span
            ^ compute_local_uses_error_message trans_ctx
                (IdTraitImpl def.def_id));
          ctx)
      ctx trans_trait_impls
  in

  let module_delimiter =
    match Config.backend () with
    | FStar -> "."
    | Coq -> "_"
    | Lean -> "."
    | HOL4 -> "_"
  in
  let file_delimiter =
    if Config.backend () = Lean then "/" else module_delimiter
  in

  (* Open the output file *)
  (* First compute the filename by replacing the extension and converting the
   * case (rust module names are snake case) *)
  let namespace, crate_name, full_dest_dir, extract_filebasename =
    match Filename.chop_suffix_opt ~suffix:".llbc" filename with
    | None ->
        (* Note that we already checked the suffix upon opening the file *)
        raise (Failure "Unreachable")
    | Some filename ->
        (* Retrieve the file basename *)
        let basename = Filename.basename filename in
        (* Convert the case *)
        let crate_name = StringUtils.to_camel_case basename in
        let crate_name =
          if Config.backend () = HOL4 then
            StringUtils.lowercase_first_letter crate_name
          else crate_name
        in
        (* We use the raw crate name for the namespaces, unless the user
           has provided one *)
        let namespace =
          match !Config.namespace with
          | Some namespace -> namespace
          | None -> (
              match Config.backend () with
              | FStar | Coq | HOL4 -> crate.name
              | Lean -> crate.name)
        in
        let full_dest_dir =
          match subdir with
          | None -> dest_dir
          | Some subdir -> Filename.concat dest_dir subdir
        in
        (*
           If the backend is Lean the module names depends on the path,
           so we generate names of the shape [Types.lean], [Funs.lean], etc.
           because those files should be placed in the proper sub-folder.

           Otherwise, we prepend the crate name to generate, e.g.,
           [Foo_Types.fst], [Foo_Funs.fst], etc.
         *)
        let filebasename =
          if !Config.split_files then
            if Config.backend () = Lean then full_dest_dir ^ "/"
            else Filename.concat full_dest_dir crate_name ^ module_delimiter
          else Filename.concat full_dest_dir crate_name
        in

        (* Concatenate *)
        (namespace, crate_name, full_dest_dir, filebasename)
  in
  [%ltrace
    "namespace: " ^ namespace ^ "\n- crate_name: " ^ crate_name
    ^ "\n- full_dest_dir: " ^ full_dest_dir ^ "\n- extract_filebasename: "
    ^ extract_filebasename];

  (* Create a directory and its missing parents, with *default* permissions *)
  let rec mkdir_p dir =
    if not (Sys.file_exists dir) then (
      mkdir_p (Filename.dirname dir);
      Sys.mkdir dir 0o777)
  in
  let mkdir_if dest_dir =
    if not (Sys.file_exists dest_dir) then (
      log#linfo (lazy ("Creating missing directory: " ^ dest_dir));
      mkdir_p dest_dir)
  in

  (* Create the directory, if necessary *)
  mkdir_if full_dest_dir;

  let needs_clauses_module =
    !Config.extract_decreases_clauses
    && not (PureUtils.FunLoopIdSet.is_empty rec_functions)
  in

  (* Copy the "Primitives" file, if necessary *)
  let _ =
    (* Retrieve the executable's directory *)
    let exe_dir = Filename.dirname Sys.argv.(0) in
    let primitives_src_dest =
      match Config.backend () with
      | FStar -> Some ("/backends/fstar/Primitives.fst", "Primitives.fst")
      | Coq -> Some ("/backends/coq/Primitives.v", "Primitives.v")
      | Lean -> None
      | HOL4 -> None
    in
    match primitives_src_dest with
    | None -> ()
    | Some (primitives_src, primitives_destname) -> (
        try
          (* TODO: stop copying the primitives file *)
          let src = open_in (exe_dir ^ primitives_src) in
          let tgt_filename = Filename.concat dest_dir primitives_destname in
          let tgt = open_out tgt_filename in
          (* Very annoying: I couldn't find a "cp" function in the OCaml libraries... *)
          try
            while true do
              (* We copy line by line *)
              let line = input_line src in
              Printf.fprintf tgt "%s\n" line
            done
          with End_of_file ->
            close_in src;
            close_out tgt;
            log#linfo (lazy ("Copied:    " ^ tgt_filename))
        with Sys_error _ ->
          [%warn_opt_span] None
            ("Could not copy the primitives file: " ^ primitives_src
           ^ ".\nYou will have to copy it/set up the project by hand."))
  in

  (* Extract the file(s) *)
  let import_prefix =
    match !Config.subdir with
    | None -> crate_name
    | Some subdir ->
        String.concat module_delimiter
          (List.filter (fun s -> s <> "") (String.split_on_char '/' subdir))
  in
  let import_prefix = import_prefix ^ module_delimiter in
  [%ltrace "import_prefix: " ^ import_prefix];

  (* File extension for the "regular" modules *)
  let ext =
    match Config.backend () with
    | FStar -> ".fst"
    | Coq -> ".v"
    | Lean -> ".lean"
    | HOL4 -> "Script.sml"
  in
  (* File extension for the opaque module *)
  let opaque_ext =
    match Config.backend () with
    | FStar -> ".fsti"
    | Coq -> ".v"
    | Lean -> ".lean"
    | HOL4 -> "Script.sml"
  in

  (* Check if there are opaque types and functions (we need this to know whether
     we need to generate interface files, etc.) *)
  let has_opaque_types, has_opaque_funs =
    crate_has_opaque_non_builtin_decls ctx true
  in

  (* Extract one or several files, depending on the configuration *)
  (if !Config.split_files then (
     let base_gen_config =
       {
         extract_types = false;
         extract_decreases_clauses = !Config.extract_decreases_clauses;
         extract_template_decreases_clauses = false;
         extract_fun_decls = false;
         extract_trait_decls = false;
         extract_trait_impls = false;
         extract_transparent = true;
         extract_opaque = false;
         extract_globals = false;
         interface = false;
       }
     in

     (*
      * Extract the types
      *)
     (* If there are opaque types, we extract in an interface *)
     (* Extract the opaque type declarations, if needed *)
     let opaque_types_module =
       if has_opaque_types then (
         (* For F*, we generate an .fsti, and let the user write the .fst.
            For the other backends, we generate a template file as a model
            for the file the user has to provide. *)
         let module_suffix, opaque_imported_suffix, custom_msg =
           match Config.backend () with
           | FStar ->
               ("TypesExternal", "TypesExternal", ": external type declarations")
           | HOL4 | Coq | Lean ->
               ( (* The name of the file we generate *)
                 "TypesExternal_Template",
                 (* The name of the file that will be imported by the Types
                    module, and that the user has to provide. *)
                 "TypesExternal",
                 ": external types.\n\
                  -- This is a template file: rename it to \"TypesExternal"
                 ^ ext ^ "\" and fill the holes." )
         in
         let opaque_filename =
           extract_filebasename ^ module_suffix ^ opaque_ext
         in
         let opaque_module = import_prefix ^ module_suffix in
         let opaque_imported_module = import_prefix ^ opaque_imported_suffix in
         let opaque_config =
           {
             base_gen_config with
             extract_opaque = true;
             extract_transparent = false;
             extract_types = true;
             extract_trait_decls = true;
             interface = true;
           }
         in
         let file_info =
           {
             filename = opaque_filename;
             namespace;
             in_namespace = false;
             open_namespace = false;
             crate_name;
             rust_module_name = crate.name;
             module_name = opaque_module;
             custom_msg;
             custom_imports = [];
             custom_includes = [];
             noncomputable = not !Config.all_computable;
           }
         in
         extract_file opaque_config ctx file_info;
         (* Return the additional dependencies *)
         [ opaque_imported_module ])
       else []
     in

     (* Extract the non opaque types *)
     let types_filename_ext =
       match Config.backend () with
       | FStar -> ".fst"
       | Coq -> ".v"
       | Lean -> ".lean"
       | HOL4 -> "Script.sml"
     in
     let types_filename = extract_filebasename ^ "Types" ^ types_filename_ext in
     let types_module = import_prefix ^ "Types" in
     let types_config =
       {
         base_gen_config with
         extract_types = true;
         extract_trait_decls = true;
         extract_opaque = false;
         interface = has_opaque_types;
       }
     in
     let file_info =
       {
         filename = types_filename;
         namespace;
         in_namespace = true;
         open_namespace = false;
         crate_name;
         rust_module_name = crate.name;
         module_name = types_module;
         custom_msg = ": type definitions";
         custom_imports = [];
         custom_includes = opaque_types_module;
         noncomputable = not !Config.all_computable;
       }
     in
     extract_file types_config ctx file_info;

     (* Extract the template clauses *)
     (if needs_clauses_module && !Config.extract_template_decreases_clauses then
        let template_clauses_filename =
          extract_filebasename ^ "Clauses" ^ file_delimiter ^ "Template" ^ ext
        in
        let template_clauses_module =
          import_prefix ^ "Clauses" ^ module_delimiter ^ "Template"
        in
        let template_clauses_config =
          { base_gen_config with extract_template_decreases_clauses = true }
        in
        let file_info =
          {
            filename = template_clauses_filename;
            namespace;
            in_namespace = true;
            open_namespace = false;
            crate_name;
            rust_module_name = crate.name;
            module_name = template_clauses_module;
            custom_msg = ": templates for the decreases clauses";
            custom_imports = [ types_module ];
            custom_includes = [];
            noncomputable = not !Config.all_computable;
          }
        in
        extract_file template_clauses_config ctx file_info);

     (* Extract the opaque fun declarations, if needed *)
     let opaque_funs_module =
       if has_opaque_funs then (
         (* For F*, we generate an .fsti, and let the user write the .fst.
            For the other backends, we generate a template file as a model
            for the file the user has to provide. *)
         let module_suffix, opaque_imported_suffix, custom_msg =
           match Config.backend () with
           | FStar ->
               ( "FunsExternal",
                 "FunsExternal",
                 ": external function declarations" )
           | HOL4 | Coq | Lean ->
               ( (* The name of the file we generate *)
                 "FunsExternal_Template",
                 (* The name of the file that will be imported by the Funs
                    module, and that the user has to provide. *)
                 "FunsExternal",
                 ": external functions.\n\
                  -- This is a template file: rename it to \
                  \"FunsExternal.lean\" and fill the holes." )
         in
         let opaque_filename =
           extract_filebasename ^ module_suffix ^ opaque_ext
         in
         let opaque_module = import_prefix ^ module_suffix in
         let opaque_imported_module = import_prefix ^ opaque_imported_suffix in
         let opaque_config =
           {
             base_gen_config with
             extract_fun_decls = true;
             extract_trait_impls = true;
             extract_globals = true;
             extract_transparent = false;
             extract_opaque = true;
             interface = true;
           }
         in
         let file_info =
           {
             filename = opaque_filename;
             namespace;
             in_namespace = false;
             open_namespace = true;
             crate_name;
             rust_module_name = crate.name;
             module_name = opaque_module;
             custom_msg;
             custom_imports = [];
             custom_includes = [ types_module ];
             noncomputable = not !Config.all_computable;
           }
         in
         extract_file opaque_config ctx file_info;
         (* Return the additional dependencies *)
         [ opaque_imported_module ])
       else []
     in

     (* Extract the functions *)
     let fun_filename = extract_filebasename ^ "Funs" ^ ext in
     let fun_module = import_prefix ^ "Funs" in
     let fun_config =
       {
         base_gen_config with
         extract_fun_decls = true;
         extract_trait_impls = true;
         extract_globals = true;
       }
     in
     let clauses_module =
       if needs_clauses_module then
         let clauses_submodule =
           if Config.backend () = Lean then "Clauses" ^ module_delimiter else ""
         in
         [ import_prefix ^ clauses_submodule ^ "Clauses" ]
       else []
     in
     let file_info =
       {
         filename = fun_filename;
         namespace;
         in_namespace = true;
         open_namespace = false;
         crate_name;
         rust_module_name = crate.name;
         module_name = fun_module;
         custom_msg = ": function definitions";
         custom_imports = [];
         custom_includes =
           [ types_module ] @ opaque_funs_module @ clauses_module;
         noncomputable = not !Config.all_computable;
       }
     in
     extract_file fun_config ctx file_info)
   else
     let gen_config =
       {
         extract_types = true;
         extract_decreases_clauses = !Config.extract_decreases_clauses;
         extract_template_decreases_clauses =
           !Config.extract_template_decreases_clauses;
         extract_fun_decls = true;
         extract_trait_decls = true;
         extract_trait_impls = true;
         extract_transparent = true;
         extract_opaque = true;
         extract_globals = true;
         interface = false;
       }
     in
     let file_info =
       {
         filename = extract_filebasename ^ ext;
         namespace;
         in_namespace = true;
         open_namespace = false;
         crate_name;
         rust_module_name = crate.name;
         module_name = crate_name;
         custom_msg = "";
         custom_imports = [];
         custom_includes = [];
         noncomputable = not !Config.all_computable;
       }
     in
     extract_file gen_config ctx file_info);

  (* Emit translation.json. *)
  EmitJson.write_if_enabled ~crate_name:crate.name
  |> Option.iter (fun path -> log#linfo (lazy ("Generated: " ^ path)));

  (* Generate the build file *)
  match Config.backend () with
  | Coq | FStar | HOL4 ->
      ()
      (* Nothing to do - TODO: we might want to generate the _CoqProject file for Coq.
         But then we can't modify it if we want to add more files for the proofs
         for instance. But we might want to put the proofs elsewhere anyway.
         Remark: there is the same problem for Lean actually.
         Maybe generate it if the user asks for it?
      *)
  | Lean ->
      (*
       * Generate the library entry point, if the crate is split between
       * different files.
       *)
      if !Config.split_files && !Config.generate_lib_entry_point then (
        let filename = Filename.concat dest_dir (crate_name ^ ".lean") in
        let out = open_out filename in
        if !Config.use_lean_modules then (
          Printf.fprintf out "module\n";
          Printf.fprintf out "public import %s.Funs\n" crate_name)
        else Printf.fprintf out "import %s.Funs\n" crate_name;
        (* Flush and close the file, log *)
        close_out out;
        log#linfo (lazy ("Generated: " ^ filename)));

      (*
       * Generate the lakefile.lean file, if the user asks for it
       *)
      if !Config.lean_gen_lakefile then (
        (* Open the file *)
        let filename = Filename.concat dest_dir "lakefile.lean" in
        let out = open_out filename in

        (* Generate the content *)
        Printf.fprintf out "import Lake\nopen Lake DSL\n\n";
        Printf.fprintf out "require mathlib from git\n";
        Printf.fprintf out
          "  \"https://github.com/leanprover-community/mathlib4.git\"\n\n";

        let package_name = StringUtils.to_snake_case crate_name in
        Printf.fprintf out "package «%s» {}\n\n" package_name;

        Printf.fprintf out "@[default_target]\nlean_lib «%s» {}\n" crate_name;

        (* No default target for now.
           Format would be:
           {[
             @[default_target]
               lean_exe «package_name» {
               root := `Main
             }
           ]}
        *)

        (* Flush and close the file *)
        close_out out;

        (* Logging *)
        log#linfo (lazy ("Generated: " ^ filename)))

(** Translate a crate and write the synthesized code to an output file. *)
let translate_crate (filename : string) (dest_dir : string)
    (subdir : string option) (crate : crate) (extracted_opaque : bool ref)
    (marked_ids : marked_ids) : unit =
  [%ltrace
    "- filename: " ^ filename ^ "\n- dest_dir: " ^ dest_dir ^ "\n- subdir: "
    ^ Print.option_to_string (fun x -> x) subdir];

  (* Translate the module to the pure AST *)
  let trans_ctx, trans_crate = translate_crate_to_pure crate marked_ids in

  extract_translated_crate filename dest_dir subdir crate trans_ctx trans_crate
    extracted_opaque
