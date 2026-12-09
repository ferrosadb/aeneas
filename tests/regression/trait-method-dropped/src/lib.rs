//! A trait with one method whose signature Aeneas cannot translate (it constrains
//! `Self::Item`, like `Iterator::cloned`). That method is dropped; the trait, its impl
//! and the code that uses its other methods must still come out.

pub trait Source {
    type Item;

    fn pull(&mut self) -> Option<Self::Item>;

    fn pull_copied<'a, T: 'a + Copy>(&mut self) -> Option<T>
    where
        Self: Source<Item = &'a T>,
    {
        match self.pull() {
            Some(x) => Some(*x),
            None => None,
        }
    }
}

pub struct Counter {
    pub n: u32,
}

impl Source for Counter {
    type Item = u32;

    fn pull(&mut self) -> Option<u32> {
        if self.n == 0 {
            None
        } else {
            self.n -= 1;
            Some(self.n)
        }
    }
}

pub fn first(c: &mut Counter) -> Option<u32> {
    c.pull()
}
