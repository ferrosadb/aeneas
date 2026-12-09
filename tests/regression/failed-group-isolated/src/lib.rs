//! A declaration group whose extraction fails half-way must leave nothing behind.
//!
//! `b as char` is not supported by the Lean extraction: printing `push_byte` raises after
//! `lift (` is already out. That half-printed body used to stay in the file, with its boxes
//! open, and every later declaration was printed inside it -- so `after`, which aeneas
//! translates fine, did not elaborate.

pub fn push_byte(s: &mut String, b: u8) {
    s.push(b as char);
}

pub fn after(x: u32) -> u32 {
    x.wrapping_add(1)
}
