//! A recursive enum with derived Clone and PartialEq: each impl's method calls the impl itself
//! through Box and Vec. The method and its impl are one recursive group.

#[derive(Clone, PartialEq)]
pub enum Tree {
    Leaf(u32),
    Node(Box<Tree>, Vec<Tree>),
}

pub fn dup(t: &Tree) -> Tree {
    t.clone()
}

pub fn same(a: &Tree, b: &Tree) -> bool {
    a == b
}
