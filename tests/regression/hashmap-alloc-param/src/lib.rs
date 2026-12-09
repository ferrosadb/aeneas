//! `HashMap<K, V, S, A>` is modelled as `HashMap K V S`: the allocator argument is dropped. A
//! function such as `HashMap::get_mut` still took `{A : Type _}`, which then occurred nowhere in
//! its printed signature, so every call failed with "don't know how to synthesize implicit
//! argument `A`". Such a parameter is now explicit, and the call passes `alloc.alloc.Global`.

use std::collections::HashMap;

pub fn bump(m: &mut HashMap<u64, u32>, k: u64) -> bool {
    match m.get_mut(&k) {
        Some(v) => {
            *v = v.wrapping_add(1);
            true
        }
        None => false,
    }
}
