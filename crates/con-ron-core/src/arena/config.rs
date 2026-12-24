//! `arena::config` — the checker's configuration.
//!
//! The Rust port of con-leche's `Cached/Config.lean`: one record for the
//! settings a run checks with.  The driver hands it to
//! `checker::intern_all_pins`, which keeps what a check reads of it in the run's
//! pin record (`Pins::max_nat_size`, `Pins::allow_axioms`), so that every
//! worker has it with the pins.
//!
//! Lean twin: con-leche's record itself (`ConLeche.Cached.Config`), at
//! `loopPartialEval := false`: this port has no partial evaluation of loops.

use crate::arena::pins::max_nat_size_default;
use crate::kernel::env::CheckMode;
use crate::ron::nat::Nat;

/// con-leche: ConLeche/Cached/Config.lean:24-36 Config
/// **The checker's configuration.**  Upstream's fourth field,
/// `loopPartialEval`, has no counterpart: `--loop-partial-evaluation` is a
/// usage error here (`cli::Bad::LoopPartialEvaluation`).
pub struct Config {
    /// the check mode (`--verified`, `--trusted`)
    pub mode: CheckMode,
    /// the largest `Nat` numeral, in bytes, the core takes in or computes
    /// (`--max-nat-size`)
    pub max_nat_size: Nat,
    /// accept every well-formed axiom, `sorryAx` among them, as an ordinary
    /// constant (`--allow-axioms`): for a caller that checks the axioms itself
    pub allow_axioms: bool,
}

/// con-leche: ConLeche/Cached/Config.lean:24-36 Config
/// The defaults: the shipped checker's without flags.
pub fn config_default() -> Config {
    Config {
        mode: CheckMode::Verified,
        max_nat_size: max_nat_size_default(),
        allow_axioms: false,
    }
}
