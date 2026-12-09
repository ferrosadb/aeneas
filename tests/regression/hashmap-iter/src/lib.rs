//! Iteration over a `HashMap`: a loop over `values`, an adapter over `values` (which passes the
//! `Iterator` instance), a loop over `&map` and over the map itself, and `drain`. Each used to
//! reach a `sorry` stub with an allocator parameter nothing could infer ("don't know how to
//! synthesize implicit argument `A`"), and the adapter named an instance that did not exist.

use std::collections::HashMap;

pub fn total(m: &HashMap<u32, u32>) -> u32 {
    let mut s = 0u32;
    for v in m.values() {
        s = s.wrapping_add(*v);
    }
    s
}

pub fn has_big(m: &HashMap<u32, u32>) -> bool {
    m.values().any(|v| *v > 10)
}

pub fn keys_sum(m: &HashMap<u32, u32>) -> u32 {
    let mut s = 0u32;
    for (k, _) in m {
        s = s.wrapping_add(*k);
    }
    s
}

pub fn into_sum(m: HashMap<u32, u32>) -> u32 {
    let mut s = 0u32;
    for (_, v) in m {
        s = s.wrapping_add(v);
    }
    s
}

pub fn drained(m: &mut HashMap<u32, u32>) -> u32 {
    let mut s = 0u32;
    for (_, v) in m.drain() {
        s = s.wrapping_add(v);
    }
    s
}
