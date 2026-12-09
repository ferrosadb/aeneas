//! The shape of serde's 'ser' side: a value is written through a sink, and the sink writes each
//! field through the value's own 'Ser'. Each trait takes the other as a bound on a method, a
//! negative occurrence, so the pair has no Lean form.

pub trait Ser {
    fn ser<S: Sink>(&self, sink: S) -> Result<S::Ok, S::Error>;
}

pub trait Sink: Sized {
    type Ok;
    type Error;
    fn field<T: Ser + ?Sized>(self, value: &T) -> Result<Self::Ok, Self::Error>;
    fn word(self, w: u32) -> Result<Self::Ok, Self::Error>;
}

impl Ser for u32 {
    fn ser<S: Sink>(&self, sink: S) -> Result<S::Ok, S::Error> {
        sink.word(*self)
    }
}
