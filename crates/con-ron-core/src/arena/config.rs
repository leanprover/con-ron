//! `arena::config` — the checker's configuration.
//!
//! The Rust port of con-leche's `Cached/Config.lean`: one record for the
//! settings a run checks with: first what the specification depends on
//! (con-leche's `CheckConfig`: the mode, `--max-nat-size`, `--allow-axioms`),
//! then the partial evaluation of loops, which changes no answer.  The driver
//! hands it to `checker::intern_all_pins`, which keeps what a check reads of it in
//! the run's pin record (`Pins::max_nat_size`, `Pins::allow_axioms`,
//! `Pins::loop_partial_eval`), so that every worker has it with the pins.
//!
//! Lean twin: con-leche's record itself (`ConLeche.Cached.Config`).

use crate::arena::pins::max_nat_size_default;
use crate::kernel::env::CheckMode;
use crate::ron::nat::Nat;

/// con-leche: ConLeche/Cached/Config.lean:20-25 Config
/// con-leche: ConLeche/Kernel/Env.lean:86-94 CoreConfig
/// con-leche: ConLeche/Kernel/Env.lean:100-106 CheckConfig
/// **The checker's configuration.**
pub struct Config {
    /// the check mode (`--verified`, `--trusted`)
    pub mode: CheckMode,
    /// the largest `Nat` numeral, in bytes, the core takes in or computes
    /// (`--max-nat-size`)
    pub max_nat_size: Nat,
    /// accept every well-formed axiom, `sorryAx` among them, as an ordinary
    /// constant (`--allow-axioms`): for a caller that checks the axioms itself
    pub allow_axioms: bool,
    /// evaluate loops partially (`--[no-]loop-partial-evaluation`): the core
    /// specialises a recursor that loops to its prefix, and head-normalises its
    /// rules once.  Verdicts do not depend on it
    pub loop_partial_eval: bool,
}

/// con-leche: ConLeche/Cached/Config.lean:20-25 Config
/// The defaults: the shipped checker's without flags.
pub fn config_default() -> Config {
    Config {
        mode: CheckMode::Verified,
        max_nat_size: max_nat_size_default(),
        allow_axioms: false,
        loop_partial_eval: true,
    }
}
