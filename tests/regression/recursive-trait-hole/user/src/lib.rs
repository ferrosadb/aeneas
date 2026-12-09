//! A type with a hand-written `Ser` (what a derive generates), and code that does not touch the
//! traits. The traits and every declaration that names them are holes; the rest is extracted as
//! usual and the file elaborates. Before, the `mutual` block of structures was rejected and each
//! later mention of `Ser` or `Sink` was an unknown identifier.

use dep::{Ser, Sink};

pub struct Point {
    pub x: u32,
    pub y: u32,
}

impl Ser for Point {
    fn ser<S: Sink>(&self, sink: S) -> Result<S::Ok, S::Error> {
        sink.field(&self.x)
    }
}

/// Generic over the trait, so `write` passes `Point`'s implementation as an instance: the
/// instance is extracted, as a hole of its type.
pub fn emit<T: Ser, S: Sink>(t: &T, sink: S) -> Result<S::Ok, S::Error> {
    t.ser(sink)
}

pub fn write<S: Sink>(p: &Point, sink: S) -> Result<S::Ok, S::Error> {
    emit(p, sink)
}

pub fn sum(p: &Point) -> u32 {
    p.x.wrapping_add(p.y)
}
