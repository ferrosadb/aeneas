//! A library constant nobody models (Duration::ZERO, f64::EPSILON) is a hole, like a function
//! nobody models. It used to be printed with no body, so the doc comment of the next declaration
//! was a parse error and every use named a constant that did not exist.

use std::time::Duration;

pub fn zero() -> Duration {
    Duration::ZERO
}

pub fn eps() -> f64 {
    f64::EPSILON
}

pub fn after(x: u32) -> u32 {
    x.wrapping_add(1)
}
