/- Iteration over `std::collections::HashMap`: a modelling boundary, not a specification.

`HashMap.lean` models a map by its entries and models no iteration, because Rust's order depends
on the hasher's random keys. Code that iterates (`values().find(..)`, `for (k, v) in &m`) still
has to elaborate, so the iterators are opaque here and every operation on them is an
uninterpreted function. That is what the `sorry` stubs it replaces amounted to, minus `sorryAx`.

What the model does not capture, and what a proof must therefore not use:

* **The items are not related to the map.** Nothing says that `values` yields the map's values,
  that `iter` yields each entry once, or that an iterator ends. A proof about a loop over a map
  can use only what the loop body does with an arbitrary item.
* **Calls are functions of their arguments**, as in `Sync.lean`: two `next` calls on the same
  iterator value return the same result in the model. Rust's iterators are consumed, so
  extracted code never makes two such calls, but a proof must not invent them.
* **No `sorryAx` marks a proof that relies on either.** These are counted as their own class
  (`boundaryModels` in `BoundaryManifest.lean`), never as closed.

Each iterator type unfolds to one opaque carrier, `HashMapIterState`, which mentions none of its
parameters, so a type that holds itself through one stays legal (see `Sync.lean`). The allocator
parameter is erased, as it is for `HashMap`.
-/
module
public import Aeneas.Std.Std.Collections.HashMap
public import Aeneas.Std.Core.Iter
public section

namespace Aeneas.Std

open Result

/-- The state behind every iterator over a `HashMap`. It mentions no type parameter. -/
opaque std.collections.hash.map.HashMapIterState : Type

/-! ## `values` -/

@[expose, rust_type "std::collections::hash::map::Values" (body := .opaque)]
def std.collections.hash.map.Values (_K _V : Type) : Type :=
  std.collections.hash.map.HashMapIterState

@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::values"
  (keepParams := [true, true, true, false])]
opaque std.collections.hash.map.HashMap.values {K V S : Type} :
  std.collections.hash.map.HashMap K V S → Result (std.collections.hash.map.Values K V)

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Values<'a, @K, @V>, &'a @V>}::next"]
opaque std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
  {K V : Type} :
  std.collections.hash.map.Values K V →
    Result ((Option V) × (std.collections.hash.map.Values K V))

@[expose, reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<std::collections::hash::map::Values<'a, @K, @V>, &'a @V>"]
def std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV (K V : Type) :
  core.iter.traits.iterator.Iterator (std.collections.hash.map.Values K V) V := {
  next := std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
}

/-! ## `iter` and `&HashMap` as `IntoIterator` -/

@[expose, rust_type "std::collections::hash::map::Iter" (body := .opaque)]
def std.collections.hash.map.Iter (_K _V : Type) : Type :=
  std.collections.hash.map.HashMapIterState

@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::iter"
  (keepParams := [true, true, true, false])]
opaque std.collections.hash.map.HashMap.iter {K V S : Type} :
  std.collections.hash.map.HashMap K V S → Result (std.collections.hash.map.Iter K V)

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::collect::IntoIterator<&'a std::collections::hash::map::HashMap<@K, @V, @S, @A>, (&'a @K, &'a @V), std::collections::hash::map::Iter<'a, @K, @V>>}::into_iter"
  (keepParams := [true, true, true, false])]
opaque SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  {K V S : Type} :
  std.collections.hash.map.HashMap K V S → Result (std.collections.hash.map.Iter K V)

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::next"]
opaque std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  {K V : Type} :
  std.collections.hash.map.Iter K V →
    Result ((Option (K × V)) × (std.collections.hash.map.Iter K V))

@[expose, reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>"]
def std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
  (K V : Type) :
  core.iter.traits.iterator.Iterator (std.collections.hash.map.Iter K V) (K × V) := {
  next := std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
}

/-! ## `HashMap` as `IntoIterator` -/

@[expose, rust_type "std::collections::hash::map::IntoIter" (keepParams := [true, true, false])
  (body := .opaque)]
def std.collections.hash.map.IntoIter (_K _V : Type) : Type :=
  std.collections.hash.map.HashMapIterState

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::collect::IntoIterator<std::collections::hash::map::HashMap<@K, @V, @S, @A>, (@K, @V), std::collections::hash::map::IntoIter<@K, @V, @A>>}::into_iter"
  (keepParams := [true, true, true, false])]
opaque std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter
  {K V S : Type} :
  std.collections.hash.map.HashMap K V S → Result (std.collections.hash.map.IntoIter K V)

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::IntoIter<@K, @V, @A>, (@K, @V)>}::next"
  (keepParams := [true, true, false])]
opaque std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next
  {K V : Type} :
  std.collections.hash.map.IntoIter K V →
    Result ((Option (K × V)) × (std.collections.hash.map.IntoIter K V))

@[expose, reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<std::collections::hash::map::IntoIter<@K, @V, @A>, (@K, @V)>"
  (keepParams := [true, true, false])]
def std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair (K V : Type) :
  core.iter.traits.iterator.Iterator (std.collections.hash.map.IntoIter K V) (K × V) := {
  next := std.collections.hash.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next
}

/-! ## `drain` -/

@[expose, rust_type "std::collections::hash::map::Drain" (keepParams := [true, true, false])
  (body := .opaque)]
def std.collections.hash.map.Drain (_K _V : Type) : Type :=
  std.collections.hash.map.HashMapIterState

/-- `drain` empties the map, which the entries model does capture: the map it returns is empty.
The iterator is still opaque, so what it yields is not related to the old entries. -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::drain"
  (keepParams := [true, true, true, false])]
opaque std.collections.hash.map.HashMap.drain {K V S : Type} :
  std.collections.hash.map.HashMap K V S →
    Result ((std.collections.hash.map.Drain K V) × (std.collections.hash.map.HashMap K V S))

@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Drain<'a, @K, @V, @A>, (@K, @V)>}::next"
  (keepParams := [true, true, false])]
opaque std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair.next
  {K V : Type} :
  std.collections.hash.map.Drain K V →
    Result ((Option (K × V)) × (std.collections.hash.map.Drain K V))

@[expose, reducible, rust_trait_impl
  "core::iter::traits::iterator::Iterator<std::collections::hash::map::Drain<'a, @K, @V, @A>, (@K, @V)>"
  (keepParams := [true, true, false])]
def std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair (K V : Type) :
  core.iter.traits.iterator.Iterator (std.collections.hash.map.Drain K V) (K × V) := {
  next := std.collections.hash.map.Drain.Insts.CoreIterTraitsIteratorIteratorPair.next
}

end Aeneas.Std
