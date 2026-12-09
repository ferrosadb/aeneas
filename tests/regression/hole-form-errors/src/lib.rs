//! `str::contains` takes a `core::str::pattern::Pattern`, a trait with a generic associated type
//! (`Searcher<'a>`) that has no translation. That is one error, and printing the trait's group then
//! fails as well. The group used to be printed again as holes, which has no form for a trait
//! declaration and reported a second error ("no hole form for this declaration group"). The gap
//! inventory counts every error, so the hole attempt made the count grow over a pin that never
//! tried. Errors while printing holes are now warnings: they follow from an error already
//! reported.

pub fn has_x(s: &str) -> bool {
    s.contains('x')
}
