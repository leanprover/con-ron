//! `ConLeche/Frontend/IdTable.lean` — the stream-index tables the parse
//! state keeps for names, levels and expressions (con-leche task #641 moved
//! them out of the scanner's records module: they are no part of the line
//! scanner).
//!
//! **One standing deviation**, §3.3's spelling: **`IdTable` is one `Vec` plus a
//! `ron::HashMap`**, and its operations are free functions rather than
//! methods, as in the rest of the core.  The three laws `IdTable.lean` proves
//! beside the structure (`get?_singleton`/`get?_insert`/`bound_eq`) are the
//! *specification* of those functions; they are theorems and are not ported
//! (§3.1 — a `Prop` is not code), but `id_table_is_its_naive_map` in this
//! module's tests exercises them as executable checks.  `IdTable.bound` and
//! `IdTable.markLinear` have no port: `export_c` asks `id_table_get` (whose
//! `is_some` is `bound` by `bound_eq`), and a Rust `Vec` has no linearity bit.

use crate::ron::hashmap::HashMap;

/// con-leche: ConLeche/Frontend/IdTable.lean:34-37 IdTable
/// A stream-index-keyed partial map: dense prefix, sparse overflow.
/// lean4export emits ids densely and in order, so the common insert is a push
/// onto the dense `Vec`; a gap or an out-of-order id goes to the sparse
/// overflow map, which is what keeps the hand-written arena fixtures with gaps
/// and out-of-order ids working.
pub struct IdTable<T> {
    pub dense: Vec<T>,
    pub sparse: HashMap<u64, T>,
}

/// con-leche: ConLeche/Frontend/IdTable.lean:34-37 IdTable
/// The empty table (Lean's field defaults `dense := #[]`, `sparse := {}`).
pub fn id_table_empty<T>() -> IdTable<T> {
    IdTable {
        dense: Vec::new(),
        sparse: HashMap::new(),
    }
}

/// con-leche: ConLeche/Frontend/IdTable.lean:39-41 IdTable.get?
/// The value at a stream index, dense `Vec` first.
pub fn id_table_get<T>(t: &IdTable<T>, i: u64) -> Option<&T> {
    let k = i as usize;
    if (k as u64) == i && k < t.dense.len() {
        Some(&t.dense[k])
    } else {
        t.sparse.get(&i)
    }
}

/// con-leche: ConLeche/Frontend/IdTable.lean:43-50 IdTable.insert
/// Bind a stream index.  The dense case is a push; a rebinding below the
/// frontier overwrites; anything beyond the frontier goes sparse.
pub fn id_table_insert<T>(t: &mut IdTable<T>, i: u64, x: T) {
    let n = t.dense.len() as u64;
    if i == n {
        t.dense.push(x);
    } else if i < n {
        t.dense[i as usize] = x;
    } else {
        t.sparse.insert(i, x);
    }
}

/// con-leche: ConLeche/Frontend/IdTable.lean:52-54 IdTable.singleton
/// A table with index 0 bound (the implicit `Name.anonymous` / `Level.zero` of
/// the format).
pub fn id_table_singleton<T>(x: T) -> IdTable<T> {
    let mut dense: Vec<T> = Vec::new();
    dense.push(x);
    IdTable {
        dense,
        sparse: HashMap::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The dense/sparse table behaves as the naive `u64 -> T` map
    /// `IdTable.lean`'s three laws specify.
    #[test]
    fn id_table_is_its_naive_map() {
        let mut t: IdTable<u64> = id_table_empty();
        assert!(id_table_get(&t, 0).is_none());
        // dense pushes, in order
        for i in 0..8u64 {
            id_table_insert(&mut t, i, i * 10);
        }
        for i in 0..8u64 {
            assert_eq!(id_table_get(&t, i), Some(&(i * 10)));
        }
        assert_eq!(t.dense.len(), 8);
        // a gap goes sparse
        id_table_insert(&mut t, 100, 1000);
        assert_eq!(id_table_get(&t, 100), Some(&1000));
        assert!(id_table_get(&t, 50).is_none());
        assert_eq!(t.dense.len(), 8);
        // a rebinding below the frontier overwrites
        id_table_insert(&mut t, 3, 999);
        assert_eq!(id_table_get(&t, 3), Some(&999));
        // singleton binds exactly index 0
        let u: IdTable<u64> = id_table_singleton(7);
        assert_eq!(id_table_get(&u, 0), Some(&7));
        assert!(id_table_get(&u, 1).is_none());
    }
}
