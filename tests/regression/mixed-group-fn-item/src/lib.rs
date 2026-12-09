//! A function that passes itself by name (`.map(total)`) is in a mixed declaration group with the
//! `FnMut`/`FnOnce` implementations of its own function item. Those implementations take a
//! reference argument, and their signatures cannot be translated (a higher-ranked lifetime). The
//! group used to be printed as nothing, so `user` named a function that did not exist. Now the
//! function is a hole and an implementation that cannot be printed is skipped, with a warning.
//!
//! `depth` calls itself through a closure, so the closure's `FnMut` and `FnOnce` implementations
//! are in its group too. These can be printed, but the `FnMut` instance names the `FnOnce` one,
//! so the implementations are printed parents first.

pub enum V {
    Int(u32),
    List(Vec<V>),
}

pub fn total(v: &V) -> u32 {
    match v {
        V::Int(i) => *i,
        V::List(xs) => xs.iter().map(total).fold(0, |a, b| a.wrapping_add(b)),
    }
}

pub fn depth(v: &V) -> u32 {
    match v {
        V::Int(_) => 1,
        V::List(xs) => xs.iter().map(|x| depth(x)).fold(0, |a, b| a.max(b)).wrapping_add(1),
    }
}

pub fn user(v: &V) -> u32 {
    total(v).wrapping_add(depth(v))
}
