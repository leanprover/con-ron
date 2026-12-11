//! The DAG census — the check that the reader really did hand back a DAG.
//!
//! FORMAT.md §2 exists because con-leche's terms are shared heavily and writing
//! the tree out would blow up exponentially — as a tree one pin variant is
//! 5.1 M nodes — and the reader's job (FORMAT.md §6.1) is to put that sharing
//! back.  A byte-identical re-dump does *not* prove it: `write.rs` interns by
//! value, so it would collapse a tree expansion back into the same bytes.
//! What proves it is counting **distinct heap nodes** reachable from the
//! parsed pin variants and finding exactly as many as the file has records —
//! one `N`, `L` or `E` record, one allocation, every later reference a cloned
//! `Rc` handle.
//!
//! The walk therefore compares pointers, taken through `Deref` (so they
//! follow `ron::ptr`'s alias, task #44).  Raw pointers are
//! only ever hashed and compared here, never dereferenced, so there is no
//! `unsafe` — and none is allowed in this crate (see the crate docs).
//!
//! The `Expr` walk is a worklist for the same reason the Lean writer's is:
//! term depth reaches the thousands.  `Name` and `Level` are shallow and
//! recur.

use std::collections::HashSet;

use con_ron_core::kernel::expr;
use con_ron_core::kernel::expr::Expr;
use con_ron_core::kernel::expr::ExprNode;
use con_ron_core::kernel::expr::ExprView;
use con_ron_core::kernel::level::Level;
use con_ron_core::kernel::level::LevelKind;
use con_ron_core::kernel::level::LevelNode;
use con_ron_core::kernel::name::Name;
use con_ron_core::kernel::name::NameKind;
use con_ron_core::kernel::name::NameNode;
use con_ron_core::kernel::nat_op_pins::NatOpPinSet;

/// How many *distinct* heap nodes a pin list reaches.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Census {
    pub names: usize,
    pub levels: usize,
    pub exprs: usize,
}

#[derive(Default)]
struct Walk {
    names: HashSet<*const NameNode>,
    levels: HashSet<*const LevelNode>,
    exprs: HashSet<*const ExprNode>,
}

impl Walk {
    fn name(&mut self, x: &Name) {
        if !self.names.insert(&*x.0 as *const NameNode) {
            return;
        }
        match &x.0.kind {
            NameKind::Anonymous => {}
            NameKind::Str(p, _) => self.name(p),
            NameKind::Num(p, _) => self.name(p),
        }
    }

    fn level(&mut self, u: &Level) {
        if !self.levels.insert(&*u.0 as *const LevelNode) {
            return;
        }
        match &u.0.kind {
            LevelKind::Zero => {}
            LevelKind::Succ(a) => self.level(a),
            LevelKind::Max(a, b) | LevelKind::Imax(a, b) => {
                self.level(a);
                self.level(b);
            }
            LevelKind::Param(n) => self.name(n),
        }
    }

    fn levels_of(&mut self, us: &[Level]) {
        for u in us {
            self.level(u);
        }
    }

    fn expr(&mut self, root: &Expr) {
        let mut stack: Vec<Expr> = vec![expr::dup(root)];
        while let Some(e) = stack.pop() {
            if !self.exprs.insert(&*e.0 as *const ExprNode) {
                continue;
            }
            match expr::view(&e) {
                ExprView::Bvar(_) | ExprView::Lit(_) => {}
                ExprView::Fvar(_, ty) => stack.push(expr::dup(ty)),
                ExprView::Sort(u) => self.level(u),
                ExprView::Const(n, us) => {
                    self.name(n);
                    self.levels_of(us);
                }
                ExprView::App(f, a) => {
                    stack.push(expr::dup(f));
                    stack.push(expr::dup(a));
                }
                ExprView::Lam(ty, b) | ExprView::ForallE(ty, b) => {
                    stack.push(expr::dup(ty));
                    stack.push(expr::dup(b));
                }
                ExprView::LetE(ty, v, b) => {
                    stack.push(expr::dup(ty));
                    stack.push(expr::dup(v));
                    stack.push(expr::dup(b));
                }
                ExprView::Proj(n, _, s) => {
                    self.name(n);
                    stack.push(expr::dup(s));
                }
            }
        }
    }

    fn exprs_of(&mut self, es: &[Expr]) {
        for e in es {
            self.expr(e);
        }
    }

}

/// The census of a `con-ron-pins/2` payload (FORMAT.md §4).  A pin
/// variant is where the sharing matters most: as a *tree* the v4.33.0 variant
/// is 5.1 M nodes against 20 183 in the DAG (DESIGN.md task #22), so a reader
/// that lost the sharing would be found here and nowhere else.
pub fn census_pins(ss: &[NatOpPinSet]) -> Census {
    let mut w = Walk::default();
    for s in ss {
        w.expr(&s.div_pin);
        w.expr(&s.mod_pin);
        w.expr(&s.gcd_pin);
        w.expr(&s.land_pin);
        w.expr(&s.lor_pin);
        w.expr(&s.xor_pin);
        w.expr(&s.shift_left_pin);
        w.expr(&s.shift_right_pin);
        w.expr(&s.string_pin);
        w.expr(&s.of_list_pin);
        w.exprs_of(&s.div_proofs);
        w.exprs_of(&s.mod_proofs);
        w.exprs_of(&s.gcd_proofs);
        w.exprs_of(&s.land_proofs);
        w.exprs_of(&s.lor_proofs);
        w.exprs_of(&s.xor_proofs);
        w.exprs_of(&s.shift_left_proofs);
        w.exprs_of(&s.shift_right_proofs);
        w.exprs_of(&s.string_proofs);
        w.exprs_of(&s.of_list_proofs);
        w.exprs_of(&s.char_of_nat_proofs);
        for tps in [
            &s.div_type_pins,
            &s.mod_type_pins,
            &s.gcd_type_pins,
            &s.land_type_pins,
            &s.lor_type_pins,
            &s.xor_type_pins,
            &s.shift_left_type_pins,
            &s.shift_right_type_pins,
            &s.string_type_pins,
            &s.of_list_type_pins,
            &s.char_of_nat_type_pins,
        ] {
            for (n, t) in tps {
                w.name(n);
                w.expr(t);
            }
        }
    }
    Census {
        names: w.names.len(),
        levels: w.levels.len(),
        exprs: w.exprs.len(),
    }
}
