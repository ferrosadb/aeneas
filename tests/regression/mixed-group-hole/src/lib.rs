//! A function mutually recursive with a trait implementation is a mixed declaration group, which
//! the extraction does not support. The group used to vanish, so `user`, which only calls the
//! implementation, named a constant that did not exist. Now its functions are emitted as holes
//! (signature, `sorry` body) and the implementation after them, so `user` elaborates and the
//! gap is counted as a `sorry`.

pub trait Size {
    fn size(&self) -> u32;
}

pub enum Tree {
    Leaf,
    Node(Box<Tree>),
}

impl Size for Tree {
    fn size(&self) -> u32 {
        size_of_tree(self)
    }
}

pub fn size_of_tree(t: &Tree) -> u32 {
    match t {
        Tree::Leaf => 1,
        Tree::Node(b) => total(&**b).wrapping_add(1),
    }
}

/// Generic, so a call passes `impl Size for Tree` as an instance: `size_of_tree` depends on the
/// implementation, which depends on `size_of_tree`.
pub fn total<S: Size>(s: &S) -> u32 {
    s.size()
}

pub fn user(t: &Tree) -> u32 {
    t.size()
}
