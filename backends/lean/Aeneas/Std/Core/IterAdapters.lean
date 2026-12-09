module
public import Aeneas.Std.Core.Iter
public import Aeneas.Std.Core.Ops
-- Same as Core/Iter.lean: `do` blocks elaborate to `Std.bind`, like extracted code.
public import Aeneas.Do.Elab
public section

@[expose] section

/-!
# Value models of the `map`, `filter` and `copied` iterator adapters

Each adapter is modelled by what it computes: `Map` applies its closure to every item,
`Filter` skips the items its predicate rejects, `Copied` yields the items themselves (a
shared borrow is erased in the translation, so copying `&T` to `T` is the identity).
These are not boundary models: nothing about them is opaque.

`Filter::next` loops until an item passes or the inner iterator ends, so it is a
`partial_fixpoint`: on an inner iterator that never ends and a predicate that never
accepts, it diverges, as the Rust does.
-/

namespace Aeneas.Std

open Result

@[rust_type "core::iter::adapters::filter::Filter"]
structure core.iter.adapters.filter.Filter (I : Type u) (P : Type v) where
  iter : I
  predicate : P

@[rust_type "core::iter::adapters::copied::Copied"]
structure core.iter.adapters.copied.Copied (I : Type u) where
  it : I

@[rust_fun "core::iter::traits::iterator::Iterator::map"]
def core.iter.traits.iterator.Iterator.map.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_FnMutInst : core.ops.function.FnMut F Clause0_Item B) :
  Self → F → Result (core.iter.adapters.map.Map Self F) :=
  fun self f => ok ⟨self, f⟩

@[rust_fun "core::iter::traits::iterator::Iterator::filter"]
def core.iter.traits.iterator.Iterator.filter.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _}
  (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_FnMutInst : core.ops.function.FnMut P Clause0_Item Bool) :
  Self → P → Result (core.iter.adapters.filter.Filter Self P) :=
  fun self predicate => ok ⟨self, predicate⟩

@[rust_fun "core::iter::traits::iterator::Iterator::copied"]
def core.iter.traits.iterator.Iterator.copied.default
  {Self : Type _} {T : Type _} {Clause2_Item : Type _}
  (_IteratorSelfSharedATInst : core.iter.traits.iterator.Iterator Self T)
  (_markerCopyInst : core.marker.Copy T)
  (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause2_Item) :
  Self → Result (core.iter.adapters.copied.Copied Self) :=
  fun self => ok ⟨self⟩

@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (FnMutInst : core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.map.Map I F → Result ((Option B) × (core.iter.adapters.map.Map I F)) :=
  fun self => do
    let (opt, iter) ← IteratorInst.next self.iter
    match opt with
    | none => ok (none, ⟨iter, self.f⟩)
    | some x => do
      let (y, f) ← FnMutInst.call_mut self.f x
      ok (some y, ⟨iter, f⟩)

@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::next"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {P : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (FnMutInst : core.ops.function.FnMut P Clause0_Item Bool)
  (self : core.iter.adapters.filter.Filter I P) :
  Result ((Option Clause0_Item) × (core.iter.adapters.filter.Filter I P)) := do
  let (opt, iter) ← IteratorInst.next self.iter
  match opt with
  | none => ok (none, ⟨iter, self.predicate⟩)
  | some x => do
    let (keep, predicate) ← FnMutInst.call_mut self.predicate x
    if keep then ok (some x, ⟨iter, predicate⟩)
    else
      (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
        IteratorInst FnMutInst ⟨iter, predicate⟩)
partial_fixpoint

@[rust_fun
  "core::iter::adapters::copied::{core::iter::traits::iterator::Iterator<core::iter::adapters::copied::Copied<@I>, @T>}::next"]
def core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {T : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I T)
  (_markerCopyInst : core.marker.Copy T) :
  core.iter.adapters.copied.Copied I → Result ((Option T) × (core.iter.adapters.copied.Copied I)) :=
  fun self => do
    let (opt, it) ← IteratorInst.next self.it
    ok (opt, ⟨it⟩)

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (FnMutInst : core.ops.function.FnMut F Clause0_Item B) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.map.Map I F) B := {
  next := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    IteratorInst FnMutInst
}

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>"]
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
  {I : Type _} {P : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (FnMutInst : core.ops.function.FnMut P Clause0_Item Bool) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.filter.Filter I P) Clause0_Item := {
  next := core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
    IteratorInst FnMutInst
}

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::copied::Copied<@I>, @T>"]
def core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
  {I : Type _} {T : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator I T)
  (markerCopyInst : core.marker.Copy T) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.copied.Copied I) T := {
  next := core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
    IteratorInst markerCopyInst
}

/-! ## `chain`

Rust's `Chain` holds both halves as options and clears the first once it is exhausted, so a
later `next` goes straight to the second. -/

@[rust_type "core::iter::adapters::chain::Chain"]
structure core.iter.adapters.chain.Chain (A : Type u) (B : Type v) where
  a : Option A
  b : Option B

@[rust_fun "core::iter::traits::iterator::Iterator::chain"]
def core.iter.traits.iterator.Iterator.chain.default
  {Self : Type _} {U : Type _} {Clause0_Item : Type _} {Clause1_IntoIter : Type _}
  (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (IntoIteratorInst : core.iter.traits.collect.IntoIterator U Clause0_Item Clause1_IntoIter) :
  Self → U → Result (core.iter.adapters.chain.Chain Self Clause1_IntoIter) :=
  fun self other => do
    let b ← IntoIteratorInst.into_iter other
    ok ⟨some self, some b⟩

/-- The second half's step: the first half is already exhausted (and cleared). -/
def core.iter.adapters.chain.Chain.next_b
  {A : Type _} {B : Type _} {Clause0_Item : Type _}
  (IteratorBInst : core.iter.traits.iterator.Iterator B Clause0_Item)
  (b : Option B) :
  Result ((Option Clause0_Item) × (core.iter.adapters.chain.Chain A B)) :=
  match b with
  | none => ok (none, ⟨none, none⟩)
  | some b => do
    let (opt, b) ← IteratorBInst.next b
    ok (opt, ⟨none, some b⟩)

@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} {B : Type _} {Clause0_Item : Type _}
  (IteratorAInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (IteratorBInst : core.iter.traits.iterator.Iterator B Clause0_Item) :
  core.iter.adapters.chain.Chain A B →
    Result ((Option Clause0_Item) × (core.iter.adapters.chain.Chain A B)) :=
  fun self =>
    match self.a with
    | none => core.iter.adapters.chain.Chain.next_b IteratorBInst self.b
    | some a => do
      let (opt, a) ← IteratorAInst.next a
      match opt with
      | some x => ok (some x, ⟨some a, self.b⟩)
      | none => core.iter.adapters.chain.Chain.next_b IteratorBInst self.b

@[reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
  {A : Type _} {B : Type _} {Clause0_Item : Type _}
  (IteratorAInst : core.iter.traits.iterator.Iterator A Clause0_Item)
  (IteratorBInst : core.iter.traits.iterator.Iterator B Clause0_Item) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.chain.Chain A B) Clause0_Item := {
  next := core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
    IteratorAInst IteratorBInst
}

/-! ## Tests

`Filter::next` skips rejected items and stops at the end.

`filter`'s predicate takes `&Item`, a higher-ranked bound the extraction does not translate
in a standalone Rust test, so its model is checked here, on a list-backed iterator. -/

private def listIter : core.iter.traits.iterator.Iterator (List Nat) Nat :=
  { next := fun l => match l with
      | [] => ok (none, [])
      | x :: xs => ok (some x, xs) }

private def isEven : Nat → Result Bool := fun x => ok (x % 2 == 0)

private def evenFn : core.ops.function.FnMut (Nat → Result Bool) Nat Bool := {
  FnOnceInst := { call_once := fun f x => f x }
  call_mut := fun f x => do
    let v ← f x
    ok (v, f)
}

example :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
      listIter evenFn ⟨[1, 3, 4, 5], isEven⟩ =
    ok (some 4, ⟨[5], isEven⟩) := by
  iterate 3 (try (rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
                  simp [listIter, evenFn, isEven]))

example :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
      listIter evenFn ⟨[1, 3], isEven⟩ =
    ok (none, ⟨[], isEven⟩) := by
  iterate 3 (try (rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
                  simp [listIter, evenFn, isEven]))

private def copyNat : core.marker.Copy Nat := { cloneInst := { clone := fun x => ok x } }

private def doubleFn : core.ops.function.FnMut (Nat → Result Nat) Nat Nat := {
  FnOnceInst := { call_once := fun f x => f x }
  call_mut := fun f x => do
    let v ← f x
    ok (v, f)
}

private def double : Nat → Result Nat := fun x => ok (2 * x)

/-! `Copied::next` yields the inner item itself; `Map::next` applies the closure. -/

example :
    core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
      listIter copyNat ⟨[7, 8]⟩ = ok (some 7, ⟨[8]⟩) := by
  simp [core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next, listIter]

example :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      listIter doubleFn ⟨[7, 8], double⟩ = ok (some 14, ⟨[8], double⟩) := by
  simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, listIter,
    doubleFn, double]

example :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      listIter doubleFn ⟨[], double⟩ = ok (none, ⟨[], double⟩) := by
  simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, listIter]

/-! `Chain::next` takes from the first half, then clears it and takes from the second. -/

example :
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      listIter listIter ⟨some [1], some [2]⟩ = ok (some 1, ⟨some [], some [2]⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.chain.Chain.next_b, listIter]

example :
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      listIter listIter ⟨some [], some [2, 3]⟩ = ok (some 2, ⟨none, some [3]⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.chain.Chain.next_b, listIter]

example :
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      listIter listIter ⟨none, some []⟩ = ok (none, ⟨none, some []⟩) := by
  simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.adapters.chain.Chain.next_b, listIter]

end Aeneas.Std
