//@ [!lean] skip
//! `Iterator::map` and the `Map` adapter translate against value models
//! (Aeneas/Std/Core/IterAdapters.lean): no `sorry` stub for the adapter, its
//! `next` or its `Iterator` instance. `filter` and `copied` are checked by the
//! examples in that file: a standalone test cannot reach them, since `filter`'s
//! predicate takes `&Item` (a higher-ranked bound) and `copied` carries an
//! associated-type constraint the translation rejects outside a crate.

fn double(x: u32) -> u32 {
    x.wrapping_mul(2)
}

pub fn doubled_range(n: u32) -> Vec<u32> {
    (0..n).map(double).collect()
}
