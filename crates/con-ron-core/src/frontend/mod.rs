//! The export parser, inside the verified core (task #84; rewritten **into the
//! store** by task #97's arena campaign, DESIGN.md §8.3 "Parsing", P4e).
//!
//! con-leche's main corollary is stated over the *file's byte chunks* since
//! its tasks #290/#294: `builtinPreludeE`, `parseChunks`, `preparePrelude`,
//! `checkDecls`, four pure steps in one `do` block
//! (`ConLeche/MainTheorem.lean`).  con-ron's capstones used to stop at the
//! fold and assume the parsed input well-formed (`hds`); this directory is
//! the parser crossing into the core so that a later task can discharge that
//! hypothesis from the parser's own refinement and state the port's own
//! chunk-level corollary.
//!
//! One Rust module per Lean file, as everywhere in the core.  The first six
//! rows are the line scanner, the index tables and the rendering helpers, which are
//! representation-free and were not rewritten by the arena campaign; the last
//! five are the parse proper, whose Lean twin is `proof/ConRon/Arena/Frontend/*`
//! (task #97-SWAP moved them here from `arena-core`):
//!
//! | Rust | Lean twin | con-leche |
//! |---|---|---|
//! | `text` | none | none — the port's message rendering (`String` is `Vec<u32>`) |
//! | `nat_decimal` | none | none — `String.toNat?` on a `natVal` literal (`ron::nat` has no decimal codec) |
//! | `scan_records` | imported, not twinned | `ConLeche/Frontend/Scan/Records.lean` |
//! | `scan_scanner` | imported, not twinned | `ConLeche/Frontend/Scan/Scanner.lean` (its specification, a JSON grammar and a schema, is con-leche's proof device and is not ported) |
//! | `id_table` | imported, not twinned | `ConLeche/Frontend/IdTable.lean` |
//! | `prelude_text` | `include_str` | `ConLeche/Frontend/Prelude.lean:57-62`'s `include_str` — **generated**, `scripts/gen-prelude.sh` |
//! | `types` | `Arena/Frontend/Types.lean` | `Frontend/Export.lean`'s verdicts |
//! | `export_c` | `Arena/Frontend/ExportC.lean` | `Frontend/ExportC.lean` |
//! | `nat_op_ground` | `Arena/Frontend/NatOpGround.lean` | `Frontend/NatOpGround.lean` |
//! | `prepare` | `Arena/Frontend/Prepare.lean` | `Frontend/Prepare.lean` |
//! | `prelude` | `Arena/Frontend/Prelude.lean` | `Frontend/Prelude.lean` |
//! | `olean` | `Arena/Frontend/Olean/*` | `Frontend/Olean/*`, task #142, its own table |
//! | `pace` | none yet | `Frontend/Pace.lean`, the pure part (task #484) |
//! | `modular` | `Arena/Modular/*` | `Driver/{Graph,Reach,Worker}.lean`, task #166, its own table |
//! | `checker_io` | none (the traits); `MainTheorem/Driver.lean` states what is assumed of an instance | `Frontend/CheckerIO.lean`'s class, task #171 |
//!
//! ## The line scanner is not twinned, and that is deliberate
//!
//! `ConLeche/Frontend/Scan/{Records,Scanner}.lean` is term-free — the two
//! import nothing but `Init`, and the records carry stream indices, strings
//! and booleans with no checker type in them — so the Lean twin *imports* it
//! rather than copying it (`Arena/Frontend/ExportC.lean`'s note has the
//! check), and so does it `Frontend/IdTable.lean`.
//! `id_table::IdTable<NIdx>` / `<LIdx>` / `<EIdx>` are the parse tables
//! (DESIGN.md §8.3's "an `Array EIdx` from export index to handle", with the
//! sparse overflow con-leche keeps for the hand-written fixtures whose
//! indices have gaps), and `text` / `nat_decimal` render the messages and
//! decode a `natVal`'s digits.  A twin of a scanner that produces
//! representation-free records would be a copy, not a port.
//!
//! `prelude_text::prelude_text()` is the same case and one more: the 67
//! byte-array chunks it is split into are a *generated* constant with
//! `scripts/gen-prelude.sh --check` behind them.
//!
//! ## The one change from the pre-arena parser: no `Expr` is ever built
//!
//! Where the `Expr`-tree parser kept an `IdTable<Expr>` of *values* and a
//! table hit was a shared node by `ron::ptr` bump, this keeps an
//! `IdTable<EIdx>` of **handles** into the persistent tier of the `EStore`,
//! and a table hit is the same shared node named by its handle.  The export's
//! own sharing is preserved exactly (con-leche's lesson 25), and the packed
//! derived word con-leche's smart constructors computed is `EStore::intern`'s
//! (task #97a's `der_of_view`, `Expr.data`'s formula verbatim).
//!
//! **No smart constructor is missing.**  con-leche's `Expr.mkApp`/`mkSort`/…
//! are `@[inline]` identity wrappers since its task #172 B3a made the derived
//! fields `@[computed_field]`s, so they reject nothing and validate nothing;
//! the only work they ever did is the derived word.  The checks the parse
//! *does* make are its own and are all here: the rebinding test,
//! `validate_ind_d`'s eleven block-consistency verdicts, the safety and
//! quotient-kind recognisers and the size guard.
//!
//! ## `AM` is `&mut AState` plus `Result<_, CheckError>`
//!
//! The Lean twin's monad is `StateT AState (Except CheckError)`; `AState` is
//! the store, the `ExprOps` memo tables and the per-declaration caches.
//!
//! Task #97 P4e part 1 narrowed that to the store alone — the parse
//! touches no memo — so every function that reads the store takes
//! `ar: &EStore` and every function that interns takes `ar: &mut EStore`,
//! beside the `st: &mut StateD` the parser already threads; only the table
//! entries (`parse_name_entry_d`/`parse_level_entry_d`/`parse_expr_entry_d`)
//! and the loop that carries them (`apply_line`, `feed_chunk`, the drivers)
//! take the whole `ar: &mut AState`, because interning is where the memo
//! tables live.
//!
//! **Neither the projection rewrite nor the in-process modeller are here any
//! more** (task #105, con-leche's `uniform-inds` merge).  Part 2 had widened
//! several dozen functions to `ar: &mut AState` for the rewrite's `ExprOps`
//! memos and threaded a `Modeller` type parameter through the whole parse for
//! the modeller seam (`crates/con-ron/src/in_model/mod.rs`'s old
//! implementation); both are deleted along with `Frontend/ProjRec.lean` and
//! `Frontend/InModel*.lean` upstream, so `process_line_core_d` and everything
//! it calls is back to reading the store immutably, and no function in this
//! directory takes a modeller any more — every inductive block installs
//! through the kernel's uniform installer instead.
//!
//! The four `Monad.lean` primitives at the bottom of `arena/env.rs`
//! (`view`, `viewN`, `readName`, `readLevel`) still stand where P4b left
//! them; nothing here depends on which of the two they take.
//!
//! ## The loop relaxation (DESIGN.md §3.4, dated 2026-09-14)
//!
//! This directory — and only this directory — may use `while`, `loop` and
//! `for … in a..b` where the cited Lean function is a per-byte or per-element
//! tail recursion.  Lean compiles those tail calls to loops; Rust does not
//! promise to, and a per-byte recursion on a long export line is a stack
//! overflow.  Extraction runs with `-loops-to-rec`, so each loop becomes a
//! `foo_loop` function that mirrors the Lean recursion one for one, which is
//! what the refinement will be stated against.  Everything else in §3.4
//! stands.

pub mod checker_io;
pub mod compare;
pub mod export_c;
pub mod id_table;
pub mod modular;
pub mod nat_decimal;
pub mod nat_op_ground;
pub mod olean;
pub mod pace;
pub mod paths;
pub mod prelude;
pub mod prelude_text;
pub mod prepare;
pub mod scan_scanner;
pub mod scan_records;
pub mod text;
pub mod types;
