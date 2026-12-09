/- Boundary models: Rust items this library models as opaque on purpose, and the check that
keeps the list honest at `lake build Aeneas`.

A boundary model claims nothing about what its operations do: every operation is an
uninterpreted function and every type unfolds to an opaque carrier. Each model's file header
states what that does not capture; the limit they share is that calls are functions of their
arguments, so a proof must not relate two calls on the same handle, and no `sorryAx` marks a
proof that does. Downstream gap reports (ferrosa's
`scripts/lean_gap_report.py`) read `boundaryModels` below and count these as their own class,
never as a closed `sorry`.

Each entry is a name and the boundary models its type mentions. `Mutex.lock` returns a
`PoisonError`, so an extraction that calls `lock` uses `PoisonError` too, though it never writes
the name: the gap report follows these edges to count it. The edges are computed here from each
declaration's type, and a listed set that differs fails the build, so they cannot drift.

The list lives in this Lean file, not in a text file beside it, so that editing it rebuilds
this module: lake tracks neither `IO.FS.readFile` nor `include_str`, and a check that does not
re-run when its input changes checks nothing. A name that does not exist would never be counted, and a name that is really a value model would
be counted as claiming nothing when it does claim something. Both fail the build here.

A name passes when it is
* an `opaque` or an `axiom` (an uninterpreted operation), or
* a definition whose body, under its binders, is an `opaque` carrier (a boundary type such as
  `OnceLock T := OnceLockState`).

Extracted code also reaches boundary models through library definitions it names instead: a
trait instance such as `MutexGuard.Insts.CoreOpsDerefDeref` holds the opaque `deref`, and a
caller that dereferences a guard names the instance, not the method. `boundaryUsers` lists every
such definition with the boundary models and other users its body names, so the gap report can
follow them too. Without it, a `sorry` stub that became a boundary model reached through an
instance would look closed. The build computes the users (every library definition whose body
reaches a boundary model, directly or through another user) and fails unless `boundaryUsers`
lists exactly them, with exactly those edges. Users are followed, never counted.

This module imports the whole library except itself, so that the computed users cover all of it.
-/
module
public import Aeneas.Std.Alloc
public import Aeneas.Std.Array
public import Aeneas.Std.Core
public import Aeneas.Std.Futures
public import Aeneas.Std.Primitives
public import Aeneas.Std.PrimitivesLemmas
public import Aeneas.Std.RawPtr
public import Aeneas.Std.Scalar
public import Aeneas.Std.Slice
public import Aeneas.Std.SliceDef
public import Aeneas.Std.SliceIter
public import Aeneas.Std.Std
public import Aeneas.Std.String
public import Aeneas.Std.StringDef
public import Aeneas.Std.StringIter
public import Aeneas.Std.Target
public import Aeneas.Data.Tuples
public import Aeneas.Std.RangeIter
public meta import Lean
public section

namespace Aeneas.Std.BoundaryManifest

open Lean Elab Command

/-- A listed name as the library declares it: extracted code opens `Aeneas.Std`. -/
meta def full (n : Name) : Name := `Aeneas.Std ++ n

/-- `none` when `n` is a boundary model in `env`, otherwise why it is not. -/
meta def check (env : Environment) (n : Name) : Option String :=
  match env.find? (full n) with
  | none => some s!"{n}: no such declaration"
  | some (.opaqueInfo _) => none
  | some (.axiomInfo _) => none
  | some (.defnInfo d) =>
    match d.value.getLambdaBody.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.opaqueInfo _) => none
      | some (.axiomInfo _) => none
      | _ => some s!"{n}: a definition whose body is {c}, which is not opaque"
    | _ => some s!"{n}: a definition with a body, so a value model"
  | some _ => some s!"{n}: not an opaque, an axiom or a carrier definition"

/-- The other listed boundary models that `n`'s type mentions, sorted. -/
meta def mentions (env : Environment) (listed : List Name) (n : Name) : List String :=
  match env.find? (full n) with
  | none => []
  | some info =>
    let used := info.type.getUsedConstants
    let hits := listed.filter fun m => m != n && used.contains (full m)
    (hits.map toString).toArray.qsort (· < ·) |>.toList

/-- `none` when the listed edges of `n` are the ones its type has. -/
meta def checkEdges (env : Environment) (listed : List Name) (n : Name) (deps : List String) :
    Option String :=
  let want := mentions env listed n
  let have_ := deps.toArray.qsort (· < ·) |>.toList
  if want == have_ then none else some s!"{n}: its type mentions {want}, listed {have_}"

/-- `n` without the `Aeneas.Std` prefix, as extracted code writes it. -/
meta def short (n : Name) : Name := n.replacePrefix `Aeneas.Std .anonymous

/-- Sorted, as strings. -/
meta def sorted (ns : _root_.Array Name) : List String :=
  (ns.map toString).qsort (· < ·) |>.toList

/-- Every library definition that is not itself a boundary model, with the constants its body
uses. Auxiliary declarations (`match_1`, `_proof_1`) are left out: they are reached only through
the definition that owns them. -/
meta def libraryDefs (env : Environment) (models : Std.HashSet Name) : _root_.Array (Name × _root_.Array Name) :=
  env.constants.fold (init := #[]) fun acc n info =>
    match info with
    | .defnInfo d =>
      if (`Aeneas.Std).isPrefixOf n && !n.isInternalDetail && !models.contains n
          && !(`Aeneas.Std.BoundaryManifest).isPrefixOf n then
        acc.push (n, d.value.getUsedConstants.filter (· != n))
      else acc
    | _ => acc

/-- One round: add every definition whose body names something already reached. -/
meta def reachStep (defs : _root_.Array (Name × _root_.Array Name)) (reached : Std.HashSet Name) :
    Std.HashSet Name :=
  defs.foldl (init := reached) fun s (n, used) =>
    if used.any reached.contains then s.insert n else s

/-- Iterate `reachStep` to its fixed point. Each round that does not stop adds a definition, so
`defs.size + 1` rounds always suffice. -/
meta def reachFix (defs : _root_.Array (Name × _root_.Array Name)) : Nat → Std.HashSet Name → Std.HashSet Name
  | 0, s => s
  | k + 1, s =>
    let s' := reachStep defs s
    if s'.size == s.size then s else reachFix defs k s'

/-- The users of the listed boundary models, each with the models and users its body names. -/
meta def computeUsers (env : Environment) (listed : List Name) : List (String × List String) :=
  let models : Std.HashSet Name := listed.foldl (fun s m => s.insert (full m)) {}
  let defs := libraryDefs env models
  let reached := reachFix defs (defs.size + 1) models
  let users := defs.filter fun (n, _) => reached.contains n && !models.contains n
  let entries := users.map fun (n, used) =>
    (toString (short n), sorted ((used.filter reached.contains).map short))
  (entries.qsort (·.1 < ·.1)).toList

/-- `none` when `boundaryUsers` is exactly `want`, otherwise what differs, as entries to paste. -/
meta def checkUsers (want : List (String × List String)) (listed : List (String × List String)) :
    List String :=
  let norm := fun (es : List (String × List String)) =>
    es.map (fun (n, ds) => (n, ds.toArray.qsort (· < ·) |>.toList))
  let want := norm want
  let have_ := norm listed
  let missing := want.filter (!have_.contains ·)
  let extra := have_.filter (!want.contains ·)
  (missing.map fun (n, ds) => s!"missing user: (\"{n}\", {ds})") ++
  (extra.map fun (n, ds) => s!"not a user, or wrong edges: (\"{n}\", {ds})")

/-- Names as extracted code writes them (it opens `Aeneas.Std`), each with the boundary models
its type mentions. One entry per boundary type or operation; carriers (`…State`) are not
listed. -/
meta def boundaryModels : List (String × List String) := [
  -- std::sync and core::sync::atomic (Aeneas/Std/Std/Sync.lean)
  ("core.sync.atomic.private.Align1", []),
  ("core.sync.atomic.private.Align8", []),
  ("core.sync.atomic.Atomic", []),
  ("core.sync.atomic.AtomicBoolAlign1U8.new",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align1"]),
  ("core.sync.atomic.AtomicBoolAlign1U8.load",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align1"]),
  ("core.sync.atomic.AtomicBoolAlign1U8.store",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align1"]),
  ("core.sync.atomic.AtomicBoolAlign1U8.swap",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align1"]),
  ("core.sync.atomic.AtomicU64Align8U64.new",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicU64Align8U64.load",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicU64Align8U64.store",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicU64Align8U64.swap",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicU64Align8U64.fetch_add",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicU64Align8U64.fetch_sub",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.new",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.load",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.store",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.swap",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.fetch_add",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.sync.atomic.AtomicUsizeAlign8Usize.fetch_sub",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("std.sync.poison.PoisonError", []),
  ("std.sync.poison.mutex.Mutex", []),
  ("std.sync.poison.mutex.MutexGuard", []),
  ("std.sync.poison.mutex.Mutex.new", ["std.sync.poison.mutex.Mutex"]),
  ("std.sync.poison.mutex.Mutex.lock",
    ["std.sync.poison.PoisonError",
     "std.sync.poison.mutex.Mutex",
     "std.sync.poison.mutex.MutexGuard"]),
  ("std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref",
    ["std.sync.poison.mutex.MutexGuard"]),
  ("std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut",
    ["std.sync.poison.mutex.MutexGuard"]),
  ("std.sync.poison.rwlock.RwLock", []),
  ("std.sync.poison.rwlock.RwLockReadGuard", []),
  ("std.sync.poison.rwlock.RwLockWriteGuard", []),
  ("std.sync.poison.rwlock.RwLock.new", ["std.sync.poison.rwlock.RwLock"]),
  ("std.sync.poison.rwlock.RwLock.read",
    ["std.sync.poison.PoisonError",
     "std.sync.poison.rwlock.RwLock",
     "std.sync.poison.rwlock.RwLockReadGuard"]),
  ("std.sync.poison.rwlock.RwLock.write",
    ["std.sync.poison.PoisonError",
     "std.sync.poison.rwlock.RwLock",
     "std.sync.poison.rwlock.RwLockWriteGuard"]),
  ("std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref",
    ["std.sync.poison.rwlock.RwLockReadGuard"]),
  ("std.sync.poison.rwlock.RwLockWriteGuard.Insts.CoreOpsDerefDerefMut.deref_mut",
    ["std.sync.poison.rwlock.RwLockWriteGuard"]),
  ("std.sync.once_lock.OnceLock", []),
  ("std.sync.once_lock.OnceLock.new", ["std.sync.once_lock.OnceLock"]),
  ("std.sync.once_lock.OnceLock.get", ["std.sync.once_lock.OnceLock"]),
  ("std.sync.once_lock.OnceLock.set", ["std.sync.once_lock.OnceLock"]),
  ("std.sync.once_lock.OnceLock.get_or_init", ["std.sync.once_lock.OnceLock"]),
  -- arc_swap (Std/ArcSwap.lean)
  ("arc_swap.Guard", []),
  ("arc_swap.ArcSwapAny", []),
  ("arc_swap.strategy.hybrid.HybridProtection", []),
  ("arc_swap.strategy.hybrid.HybridStrategy", []),
  ("Shared0T.Insts.Arc_swapAs_rawAsRaw.as_raw", []),
  ("arc_swap.Guard.Insts.CoreOpsDerefDeref.deref", ["arc_swap.Guard"]),
  ("arc_swap.ArcSwapAny.Insts.CoreConvertFrom.from", ["arc_swap.ArcSwapAny"]),
  ("arc_swap.ArcSwapAny.load_full", ["arc_swap.ArcSwapAny"]),
  ("arc_swap.ArcSwapAny.load", ["arc_swap.ArcSwapAny", "arc_swap.Guard"]),
  ("arc_swap.ArcSwapAny.store", ["arc_swap.ArcSwapAny"]),
  ("arc_swap.ArcSwapAny.swap", ["arc_swap.ArcSwapAny"]),
  ("arc_swap.ArcSwapAny.compare_and_swap", ["arc_swap.ArcSwapAny", "arc_swap.Guard"]),
  ("arc_swap.ArcSwapAnyArcSTClause0_Clause0_ProtectedClause0_Clause0_Clause0_BaseClause0_Clause1_Base.from_pointee",
    ["arc_swap.ArcSwapAny"]),
  ("arc_swap.ArcSwapAnyOptionArcSTClause0_Clause0_ProtectedClause0_Clause0_Clause0_BaseClause0_Clause1_Base.empty",
    ["arc_swap.ArcSwapAny"]),
  ("alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.from_ptr", []),
  ("alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.as_ptr", []),
  ("alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.into_ptr", []),
  ("core.option.Option.Insts.Arc_swapRef_cntRefCnt.from_ptr", []),
  ("core.option.Option.Insts.Arc_swapRef_cntRefCnt.as_ptr", []),
  ("core.option.Option.Insts.Arc_swapRef_cntRefCnt.into_ptr", []),
  ("arc_swap.strategy.hybrid.HybridProtection.Insts.CoreBorrowBorrow.borrow",
    ["arc_swap.strategy.hybrid.HybridProtection"]),
  ("arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected.into_inner",
    ["arc_swap.strategy.hybrid.HybridProtection"]),
  ("arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected.from_inner",
    ["arc_swap.strategy.hybrid.HybridProtection"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.CoreDefaultDefault.default",
    ["arc_swap.strategy.hybrid.HybridStrategy"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base.wait_for_readers",
    ["arc_swap.strategy.hybrid.HybridStrategy",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base.load",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridStrategy",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedCaSTHybridProtectionClause0_BaseClause0_Base.compare_and_swap",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridStrategy",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("alloc.sync.Weak", []),
  ("alloc.sync.Arc.downgrade", ["alloc.sync.Weak"]),
  ("alloc.sync.WeakTGlobal.new", ["alloc.sync.Weak"]),
  ("alloc.sync.Weak.upgrade", ["alloc.sync.Weak"]),
  ("alloc.sync.Weak.Insts.CoreCloneClone.clone", ["alloc.sync.Weak"]),
  ("core.io.error.Error", []),
  ("std.ffi.os_str.OsStr", []),
  ("std.fs.File", []),
  ("std.fs.Metadata", []),
  ("std.fs.OpenOptions", []),
  ("std.path.Path", []),
  ("std.path.PathBuf", []),
  ("Str.Insts.CoreConvertAsRefOsStr.as_ref", ["std.ffi.os_str.OsStr"]),
  ("std.fs.read", ["core.io.error.Error", "std.path.Path"]),
  ("std.fs.write", ["core.io.error.Error", "std.path.Path"]),
  ("std.fs.File.open", ["core.io.error.Error", "std.fs.File", "std.path.Path"]),
  ("std.fs.File.create", ["core.io.error.Error", "std.fs.File", "std.path.Path"]),
  ("std.fs.File.set_len", ["core.io.error.Error", "std.fs.File"]),
  ("std.fs.OpenOptions.new", ["std.fs.OpenOptions"]),
  ("std.fs.OpenOptions.read", ["std.fs.OpenOptions"]),
  ("std.fs.OpenOptions.write", ["std.fs.OpenOptions"]),
  ("std.fs.OpenOptions.create", ["std.fs.OpenOptions"]),
  ("std.fs.OpenOptions.open",
    ["core.io.error.Error",
     "std.fs.File",
     "std.fs.OpenOptions",
     "std.path.Path"]),
  ("std.fs.Metadata.len", ["std.fs.Metadata"]),
  ("std.fs.remove_file", ["core.io.error.Error", "std.path.Path"]),
  ("std.fs.metadata", ["core.io.error.Error", "std.fs.Metadata", "std.path.Path"]),
  ("std.fs.rename", ["core.io.error.Error", "std.path.Path"]),
  ("std.fs.create_dir_all", ["core.io.error.Error", "std.path.Path"]),
  ("std.path.PathBuf.Insts.CoreConvertFromString.from", ["std.path.PathBuf"]),
  ("std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref", ["std.path.Path", "std.path.PathBuf"]),
  ("std.path.Path.new", ["std.ffi.os_str.OsStr", "std.path.Path"]),
  ("std.path.Path.to_path_buf", ["std.path.Path", "std.path.PathBuf"]),
  ("std.path.Path.parent", ["std.path.Path"]),
  ("std.path.Path.file_name", ["std.ffi.os_str.OsStr", "std.path.Path"]),
  ("std.path.Path.join", ["std.path.Path", "std.path.PathBuf"]),
  ("std.path.Path.exists", ["std.path.Path"]),
  ("Str.Insts.CoreConvertAsRefPath.as_ref", ["std.path.Path"]),
  ("std.collections.hash.map.HashMapIterState", []),
  ("std.collections.hash.map.Values", []),
  ("std.collections.hash.map.HashMap.values", ["std.collections.hash.map.Values"]),
  ("std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next", ["std.collections.hash.map.Values"]),
  ("std.collections.hash.map.Iter", []),
  ("std.collections.hash.map.HashMap.iter", ["std.collections.hash.map.Iter"]),
  ("SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter", ["std.collections.hash.map.Iter"]),
  ("std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next", ["std.collections.hash.map.Iter"]),
  ("std.collections.hash.map.IntoIter", []),
  ("std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter", ["std.collections.hash.map.IntoIter"]),
  ("std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next", ["std.collections.hash.map.IntoIter"]),
  ("std.collections.hash.map.Drain", []),
  ("std.collections.hash.map.HashMap.drain", ["std.collections.hash.map.Drain"]),
  ("std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair.next", ["std.collections.hash.map.Drain"])
]

/-- Library definitions whose bodies reach a boundary model, as extracted code writes them, each
with the boundary models and other users its body names. Computed and checked below. -/
meta def boundaryUsers : List (String × List String) := [
  ("Shared0T.Insts.Arc_swapAs_rawAsRaw", ["Shared0T.Insts.Arc_swapAs_rawAsRaw.as_raw"]),
  ("Str.Insts.CoreConvertAsRefOsStr",
    ["Str.Insts.CoreConvertAsRefOsStr.as_ref",
     "std.ffi.os_str.OsStr"]),
  ("Str.Insts.CoreConvertAsRefPath", ["Str.Insts.CoreConvertAsRefPath.as_ref", "std.path.Path"]),
  ("alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt",
    ["alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.as_ptr",
     "alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.from_ptr",
     "alloc.sync.Arc.Insts.Arc_swapRef_cntRefCnt.into_ptr"]),
  ("alloc.sync.Weak.Insts.CoreCloneClone",
    ["alloc.sync.Weak",
     "alloc.sync.Weak.Insts.CoreCloneClone.clone"]),
  ("arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected.from_inner",
     "arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected.into_inner",
     "arc_swap.strategy.hybrid.HybridProtection.Insts.CoreBorrowBorrow"]),
  ("arc_swap.strategy.hybrid.HybridProtection.Insts.CoreBorrowBorrow",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridProtection.Insts.CoreBorrowBorrow.borrow"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedCaSTHybridProtectionClause0_BaseClause0_Base",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridStrategy",
     "arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedCaSTHybridProtectionClause0_BaseClause0_Base.compare_and_swap",
     "arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base",
    ["arc_swap.strategy.hybrid.HybridProtection",
     "arc_swap.strategy.hybrid.HybridProtection.Insts.Arc_swapStrategySealedProtected",
     "arc_swap.strategy.hybrid.HybridStrategy",
     "arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base.load",
     "arc_swap.strategy.hybrid.HybridStrategy.Insts.Arc_swapStrategySealedInnerStrategyTHybridProtectionClause0_Base.wait_for_readers"]),
  ("arc_swap.strategy.hybrid.HybridStrategy.Insts.CoreDefaultDefault",
    ["arc_swap.strategy.hybrid.HybridStrategy",
     "arc_swap.strategy.hybrid.HybridStrategy.Insts.CoreDefaultDefault.default"]),
  ("arc_swap.strategy.sealed.CaS.casesOn",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.CaS.mk.noConfusion",
    ["arc_swap.strategy.sealed.CaS.noConfusion",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.CaS.noConfusion",
    ["arc_swap.strategy.sealed.CaS.casesOn",
     "arc_swap.strategy.sealed.CaS.noConfusionType",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.CaS.noConfusionType",
    ["arc_swap.strategy.sealed.CaS.casesOn",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.CaS.recOn",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.InnerStrategy.casesOn",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.InnerStrategy.mk.noConfusion",
    ["arc_swap.strategy.sealed.InnerStrategy.noConfusion",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.InnerStrategy.noConfusion",
    ["arc_swap.strategy.sealed.InnerStrategy.casesOn",
     "arc_swap.strategy.sealed.InnerStrategy.noConfusionType",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.InnerStrategy.noConfusionType",
    ["arc_swap.strategy.sealed.InnerStrategy.casesOn",
     "core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("arc_swap.strategy.sealed.InnerStrategy.recOn",
    ["core.sync.atomic.Atomic",
     "core.sync.atomic.private.Align8"]),
  ("core.option.Option.Insts.Arc_swapRef_cntRefCnt",
    ["core.option.Option.Insts.Arc_swapRef_cntRefCnt.as_ptr",
     "core.option.Option.Insts.Arc_swapRef_cntRefCnt.from_ptr",
     "core.option.Option.Insts.Arc_swapRef_cntRefCnt.into_ptr"]),
  ("std.path.Path.Insts.CoreConvertAsRefPath",
    ["std.path.Path",
     "std.path.Path.Insts.CoreConvertAsRefPath.as_ref"]),
  ("std.path.Path.Insts.CoreConvertAsRefPath.as_ref", ["std.path.Path"]),
  ("std.sync.poison.PoisonError.Insts.CoreFmtDebug",
    ["std.sync.poison.PoisonError",
     "std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt"]),
  ("std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt", ["std.sync.poison.PoisonError"]),
  ("std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV", ["std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next", "std.collections.hash.map.Values"]),
  ("std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV", ["std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next", "std.collections.hash.map.Iter"]),
  ("std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair", ["std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next", "std.collections.hash.map.IntoIter"]),
  ("std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair", ["std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair.next", "std.collections.hash.map.Drain"])
]

run_cmd do
  let env ← getEnv
  let listed := boundaryModels.map (·.1.toName)
  if listed.isEmpty then
    throwError "boundaryModels lists nothing"
  let bad := listed.filterMap (check env)
  let edges := boundaryModels.filterMap fun (n, deps) => checkEdges env listed n.toName deps
  let users := checkUsers (computeUsers env listed) boundaryUsers
  unless bad.isEmpty && edges.isEmpty && users.isEmpty do
    throwError m!"boundaryModels is out of step with the library:\n{"\n".intercalate (bad ++ edges ++ users)}"

end Aeneas.Std.BoundaryManifest
