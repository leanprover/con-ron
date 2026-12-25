//! `ConLeche/Driver/Compare.lean` — a challenge and its solution, the pure parts
//! (task #165).
//!
//! What the compared run decides of the records and of the `--constant` names
//! before anything is checked: the name a record is found under ([`rec_key`]),
//! its kind for the messages ([`rec_kind`]), which theorems of an `--olean`
//! challenge are holes ([`read_holes`]), a theorem read as the hole it is
//! ([`hole_record`], [`hole_records`]), and a `--constant` name that is no
//! declaration of the challenge module ([`foreign_constant`], over the homes the
//! challenge's read reports, `records::homes_of`).  The run itself, its reads and
//! its lines (`compareG`, `fallbackOnly`, `hoistedNote`, `readFailed`) are the
//! driver's, in `crates/con-ron`.
//!
//! ## Deviations
//!
//! * **`recKey` of an inductive block with no type is `None`**, upstream's
//!   `.anonymous`: a handle of the anonymous name is interned, and this reads a
//!   record without a store.  No block the preparation accepts is empty.
//! * Names are compared by handle: one store interns both reads' names, so equal
//!   names are equal handles.

use crate::arena::env;
use crate::arena::env::IDeclaration;
use crate::arena::handle::NIdx;
use crate::arena::justify::builtin_axiom_name;
use crate::arena::monad::AState;
use crate::arena::pins::pin_sorry_ax;
use crate::arena::store::{EStore, PersTier};
use crate::frontend::nat_op_ground::UsedConsts;
use crate::kernel::core_types::CheckError;
use crate::arena::inductives::struct_parts::mentions_const;
use crate::frontend::checker_io::CheckerFs;
use crate::frontend::olean::files;
use crate::frontend::olean::lazy;
use crate::frontend::olean::records;
use crate::frontend::olean::records::{ModRef, ValueCache};
use crate::frontend::olean::spec;
use crate::frontend::olean::view;
use crate::frontend::text;
use crate::ron::hashmap::Dup;
use crate::ron::hashmap::Eq2;
use crate::ron::hashmap2::HashMap2;

/// con-leche: ConLeche/Driver/Compare.lean:47-51 recKey
/// **The name a record is found under**: its constant's, an inductive block's
/// first (`None` for a block with no type, module note).
pub fn rec_key(d: &IDeclaration) -> Option<NIdx> {
    match d {
        IDeclaration::AxiomDecl(cv) => Some(cv.name.dup2()),
        IDeclaration::DefnDecl(cv, _, _) => Some(cv.name.dup2()),
        IDeclaration::ThmDecl(cv, _) => Some(cv.name.dup2()),
        IDeclaration::OpaqueDecl(cv, _) => Some(cv.name.dup2()),
        IDeclaration::QuotDecl(_, cv) => Some(cv.name.dup2()),
        IDeclaration::IndDecl(b, _) => {
            if b.len() == 0 {
                None
            } else {
                Some(env::i_constant_info_name(&b[0]))
            }
        }
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:53-60 recKind
/// A record's kind, for the messages.
pub fn rec_kind(d: &IDeclaration) -> Vec<u32> {
    match d {
        IDeclaration::AxiomDecl(_) => { const M: [u32; 5] = [97, 120, 105, 111, 109]; crate::kernel::core_types::code_points(&M) },
        IDeclaration::DefnDecl(_, _, _) => { const M: [u32; 10] = [100, 101, 102, 105, 110, 105, 116, 105, 111, 110]; crate::kernel::core_types::code_points(&M) },
        IDeclaration::ThmDecl(_, _) => { const M: [u32; 7] = [116, 104, 101, 111, 114, 101, 109]; crate::kernel::core_types::code_points(&M) },
        IDeclaration::OpaqueDecl(_, _) => { const M: [u32; 15] = [111, 112, 97, 113, 117, 101, 32, 99, 111, 110, 115, 116, 97, 110, 116]; crate::kernel::core_types::code_points(&M) },
        IDeclaration::QuotDecl(_, _) => { const M: [u32; 17] = [113, 117, 111, 116, 105, 101, 110, 116, 32, 99, 111, 110, 115, 116, 97, 110, 116]; crate::kernel::core_types::code_points(&M) },
        IDeclaration::IndDecl(_, _) => { const M: [u32; 14] = [105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 116, 121, 112, 101]; crate::kernel::core_types::code_points(&M) },
    }
}

/// con-leche: none — the reference a theorem's record holds for its value,
/// `readHoles`'s and `holeRecord`'s pattern `.thmDecl _ (.bvar code)`.
pub fn hole_code(pers: &PersTier, ar: &EStore, d: &IDeclaration) -> Option<u64> {
    match d {
        IDeclaration::ThmDecl(_, v) => lazy::value_code(pers, ar, v),
        _ => None,
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:62-80 readHoles
/// One record of [`read_holes`]: whether it is a theorem whose value uses
/// `sorryAx`.  What the theorem's file says its value uses (`u`, the read's used
/// constants: `OleanRead`'s `UsedConsts`) tells whether to read the value; the
/// value read decides.
pub fn read_hole<F: CheckerFs, U: UsedConsts>(fs: &F, pk: &spec::OleanPins, pers: &PersTier, st: &mut AState, sp: &files::Roots, values: &Vec<ModRef>, u: &U, c: &mut ValueCache, d: &IDeclaration, code: u64) -> Result<bool, CheckError> {
    let us = match u.used_consts(pers, st, d) {
        Err(e) => return Err(e),
        Ok(us) => us,
    };
    let sa = match pin_sorry_ax(st) {
        Err(e) => return Err(e),
        Ok(sa) => sa,
    };
    if env::nidx_vec_contains(&us, &sa) {
        match records::read_value(fs, pk, pers, &mut st.store, sp, values, c, code) {
            Err(e) => Err(e),
            Ok(v) => mentions_const(pers, st, &sa, &v),
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:62-80 readHoles
/// Lean twin: `proof/ConRon/Arena/Frontend/Compare.lean:66-80 readHoles` — **the
/// holes among the theorems of `ds`**: the references of the values that use
/// `sorryAx` ([`read_hole`]).
pub fn read_holes<F: CheckerFs, U: UsedConsts>(fs: &F, pk: &spec::OleanPins, pers: &PersTier, st: &mut AState, sp: &files::Roots, values: &Vec<ModRef>, u: &U, c: &mut ValueCache, ds: &Vec<IDeclaration>) -> Result<HashMap2<u64, bool>, CheckError> {
    let mut holes: HashMap2<u64, bool> = HashMap2::new();
    let mut i: usize = 0;
    while i < ds.len() {
        match hole_code(pers, &st.store, &ds[i]) {
            None => (),
            Some(code) => match read_hole(fs, pk, pers, st, sp, values, u, c, &ds[i], code) {
                Err(e) => return Err(e),
                Ok(true) => {
                    holes.insert(code, true);
                }
                Ok(false) => (),
            },
        }
        i += 1;
    }
    Ok(holes)
}

/// con-leche: ConLeche/Driver/Compare.lean:82-89 holeRecord
/// Lean twin: `proof/ConRon/Arena/Frontend/Compare.lean:82-94 holeRecord` — **a theorem
/// read as the hole it is** (`--olean --compare`): a theorem whose value is one
/// of `holes` ([`read_holes`]) is the axiom of its statement; a theorem at a
/// built-in axiom's name keeps its own check, and every other record is itself.
pub fn hole_record(holes: &HashMap2<u64, bool>, pers: &PersTier, st: &mut AState, d: &IDeclaration) -> Result<IDeclaration, CheckError> {
    match d {
        IDeclaration::ThmDecl(cv, v) => match builtin_axiom_name(st, &cv.name) {
            Err(e) => Err(e),
            Ok(true) => Ok(env::i_declaration_dup(d)),
            Ok(false) => match lazy::value_code(pers, &st.store, v) {
                Some(code) => {
                    if holes.contains_key(&code) {
                        Ok(IDeclaration::AxiomDecl(env::i_constant_val_dup(cv)))
                    } else {
                        Ok(env::i_declaration_dup(d))
                    }
                }
                None => Ok(env::i_declaration_dup(d)),
            },
        },
        _ => Ok(env::i_declaration_dup(d)),
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:153-159 chalRecords
/// Lean twin: `proof/ConRon/Arena/Frontend/Compare.lean:96-103 holeRecordsGo` — the cited
/// `recs.map (holeRecord holes)`: every record from cursor `i` through
/// [`hole_record`], onto `out`.  A loop, one iteration per record
/// (`arena::stream_index::build_index`'s reason).
pub fn hole_records(holes: &HashMap2<u64, bool>, pers: &PersTier, st: &mut AState, ds: &Vec<IDeclaration>, i: usize, out: Vec<IDeclaration>) -> Result<Vec<IDeclaration>, CheckError> {
    let mut out: Vec<IDeclaration> = out;
    let mut i: usize = i;
    loop {
        if i >= ds.len() {
            return Ok(out);
        }
        match hole_record(holes, pers, st, &ds[i]) {
            Err(e) => return Err(e),
            Ok(d) => {
                out.push(d);
                i = i + 1;
            }
        }
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:161-250 compareG
/// Lean twin: `proof/ConRon/Arena/Frontend/Compare.lean:105-109 otherCodes` — the
/// cited `valueCodes.filter (!holeCodes.contains ·)`: the references the holes'
/// reading has not read.
pub fn other_codes(holes: &HashMap2<u64, bool>, codes: &Vec<u64>) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < codes.len() {
        if !holes.contains_key(&codes[i]) {
            out.push(codes[i]);
        }
        i += 1;
    }
    out
}

/// con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
/// `homes[c]? != some challenge`: `c` is not a declaration of the challenge module.
pub fn foreign_at(homes: &HashMap2<NIdx, NIdx>, challenge: &NIdx, c: &NIdx) -> bool {
    match homes.get(c) {
        None => true,
        Some(h) => !h.eq2(challenge),
    }
}

/// con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
/// `cs.find? (homes[·]? != some challenge)`, as a position (`cs.len()`: none).
pub fn first_foreign(homes: &HashMap2<NIdx, NIdx>, challenge: &NIdx, cs: &Vec<NIdx>) -> usize {
    let mut i = 0usize;
    while i < cs.len() {
        if foreign_at(homes, challenge, &cs[i]) {
            return i;
        }
        i += 1;
    }
    i
}

/// con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
/// **A `--constant` name that is no declaration of the challenge module**, and
/// why; `homes` the challenge closure's (`records::homes_of`).
pub fn foreign_constant(pers: &PersTier, ar: &EStore, constants: &Option<Vec<NIdx>>, challenge: &NIdx, homes: &HashMap2<NIdx, NIdx>) -> Option<Vec<u32>> {
    match constants {
        None => None,
        Some(cs) => {
            let i = first_foreign(homes, challenge, cs);
            if i < cs.len() {
                let t = text::cat3({ const M: [u32; 11] = [45, 45, 99, 111, 110, 115, 116, 97, 110, 116, 61]; crate::kernel::core_types::code_points(&M) }, &view::name_text(pers, ar, &cs[i]), &{ const M: [u32; 44] = [58, 32, 110, 111, 116, 32, 97, 32, 100, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 32, 111, 102, 32, 116, 104, 101, 32, 99, 104, 97, 108, 108, 101, 110, 103, 101, 32, 109, 111, 100, 117, 108, 101, 32]; crate::kernel::core_types::code_points(&M) });
                let t = text::cat(t, &view::name_text(pers, ar, challenge));
                match homes.get(&cs[i]) {
                    Some(h) => Some(text::cat3(t, &{ const M: [u32; 8] = [32, 40, 105, 116, 32, 105, 115, 32]; crate::kernel::core_types::code_points(&M) }, &text::cat(view::name_text(pers, ar, h), &{ const M: [u32; 3] = [39, 115, 41]; crate::kernel::core_types::code_points(&M) }))),
                    None => Some(text::cat(t, &{ const M: [u32; 39] = [32, 40, 110, 111, 32, 109, 111, 100, 117, 108, 101, 32, 111, 102, 32, 105, 116, 115, 32, 99, 108, 111, 115, 117, 114, 101, 32, 100, 101, 99, 108, 97, 114, 101, 115, 32, 105, 116, 41]; crate::kernel::core_types::code_points(&M) })),
                }
            } else {
                None
            }
        }
    }
}
