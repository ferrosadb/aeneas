//! Two ways a declaration failed to elaborate as a whole.
//!
//! `token` is a module and also a parameter name. In Lean the parameter shadows the namespace,
//! so `token.Claims` in the signature was read as a projection of the string ("Invalid field").
//!
//! `Error::Ext` holds an external type that is not translated. Its field printed as a
//! "Could not find" placeholder, and the whole enum was rejected, so every use of `Error` was an
//! unknown identifier. The external type is now a hole like a local one.

pub mod token {
    pub struct Claims {
        pub subject: u32,
    }

    pub enum Error {
        Ext(dep::ExtError),
        Expired(u32),
    }

    pub fn check(token: &str, now: u32) -> Result<Claims, Error> {
        if token.len() as u32 > now {
            Err(Error::Expired(now))
        } else {
            Ok(Claims { subject: now })
        }
    }
}

pub fn expired_at(e: &token::Error) -> u32 {
    match e {
        token::Error::Expired(t) => *t,
        token::Error::Ext(_) => 0,
    }
}
