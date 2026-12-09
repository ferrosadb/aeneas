//! A struct with a `dyn` field cannot be translated ("Dynamic trait types are not supported
//! yet"). It used to vanish, so every function reading its fields printed "Could not find: type
//! name" placeholders, and Lean rejected each projection. The type is now a hole and those
//! functions are holes; code that only passes the struct along still elaborates.

pub struct Config {
    pub limit: u32,
    pub hook: Box<dyn Fn(u32) -> u32>,
}

pub fn limit_of(c: &Config) -> u32 {
    c.limit
}

pub fn double_limit(c: &Config) -> u32 {
    limit_of(c).wrapping_mul(2)
}
