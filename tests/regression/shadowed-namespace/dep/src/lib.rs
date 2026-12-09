//! An external type Aeneas cannot translate: it holds a `dyn` field.

pub struct ExtError {
    pub code: u32,
    pub source: Box<dyn Fn() -> u32>,
}
