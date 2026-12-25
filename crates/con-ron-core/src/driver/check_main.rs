//! `driver::check_main` — con-leche's `Driver/CheckMain.lean`: the check of a
//! lean4export file and of an `.olean` closure, over `CheckerIo` (DESIGN.md
//! §3.9, task #171).
//!
//! ```text
//! intern_reserved_pins → builtin_prelude_e → parse_source (FileChunks)
//!   → prepare_d → decode_embedded → intern_all_pins
//!   → build_index → freeze_tier → par_map_workers (JobStep) → thaw_tier
//! ```
//!
//! — one call per step premise of the staged lemmas (`ConRon.MainTheorem.Stages`'s
//! `h1`…`h8`), in that order, on one `AState::empty()` and one
//! `PersTier::empty()`.  What a run prints goes through the instance's
//! notifications (`Note` and the store-reading ones), whose rendering is the
//! binary's text.

use crate::arena::axiom_rule::{axiom_rule, declares_sorry, non_std_axiom, StoredValues, ValueSource};
use crate::arena::checker;
use crate::arena::config::Config;
use crate::arena::core::enter_record;
use crate::arena::core::leave_record;
use crate::arena::env;
use crate::arena::handle::EIdx;
use crate::arena::handle::NIdx;
use crate::arena::handle::ETAG_BVAR;
use crate::arena::monad;
use crate::arena::env::IDeclaration;
use crate::arena::justify::Solution;
use crate::arena::monad::AState;
use crate::arena::nat_op_pin_set::INatOpPinSet;
use crate::arena::pins;
use crate::arena::pins::Pins;
use crate::arena::store::EStore;
use crate::arena::store::PersTier;
use crate::arena::stream_index;
use crate::arena::stream_index::IStreamIndex;
use crate::driver::cli::Args;
use crate::frontend::checker_io::CheckerFs;
use crate::frontend::checker_io::CheckerIo;
use crate::frontend::checker_io::FileChunks;
use crate::frontend::checker_io::Step;
use crate::frontend::checker_io::WorkerNote;
use crate::frontend::checker_io::WorkerNotes;
use crate::frontend::export_c;
use crate::frontend::nat_op_ground;
use crate::frontend::nat_op_ground::DeclUsedConsts;
use crate::frontend::nat_op_ground::UsedConsts;
use crate::frontend::olean::lazy;
use crate::frontend::olean::files::Roots;
use crate::frontend::olean::records;
use crate::frontend::olean::records::ModRef;
use crate::frontend::olean::records::OleanRead;
use crate::frontend::olean::records::ValueCache;
use crate::frontend::olean::spec::OleanPins;
use crate::frontend::prelude;
use crate::frontend::prepare;
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env::CheckMode;
use crate::kernel::expr::str_copy;
use crate::kernel::name;
use crate::kernel::name::Name;
use crate::kernel::nat_op_pins::NatOpPinSet;
use crate::kernel::pins_decode;
use crate::ron::hashmap::Dup;

/// con-leche: ConLeche/Driver/CheckMain.lean:70-75 diagLine
/// **A line of the run that reads no store**, as a structured event.  The
/// instance renders each in the binary's words (`StdIo::note`), a verdict with
/// the run's configuration (`CheckerIo::run_config`).
pub enum Note {
    /// no arguments: the invocation forms, and the pointer to `--help`
    Synopsis,
    /// the reserved-name pins did not intern
    ReservedPins(CheckError),
    /// the built-in prelude failed, at its line
    Prelude(CheckError, u64),
    /// a read of the file failed: the file, the message
    ReadFailed(Vec<u32>, Vec<u32>),
    /// the stream failed, at its line: the file
    Parse(CheckError, u64, Vec<u32>),
    /// the preparation or the pin walk failed
    Frontend(CheckError),
    /// a theorem's value no check reads failed to read (upstream task #651)
    OtherValues(CheckError),
    /// the accept line: the file's record count, and whether the file declares
    /// non-standard axioms (said where the run allows them)
    Accepted(u64, bool),
    /// the `.olean` read failed, at its line: the roots
    OleanRead(CheckError, u64, Vec<Name>),
    /// the graph check's reserved-name pins did not intern
    GraphPins(CheckError),
    /// the graph check failed
    GraphFailed(CheckError),
    /// `--modular`'s graph is checked: its module count (at a pace that is on)
    ModularGraph(u64),
    /// `--modular`'s modules could not be run: the message
    ModularThreads(Vec<u32>),
    /// `--modular`'s modules are done (at a pace that is on)
    ModularDone,
    /// `--modular`'s accept line: the module count, and whether a module
    /// declares non-standard axioms
    ModularAccepted(u64, bool),
    /// `--modular`'s failure line: the modules not accepted, of how many, the
    /// first in the graph's order
    ModularFailed(u64, u64, Name),
    /// a compared run's challenge walk failed, in `--modular` (the mode named)
    GraphFailedMode(CheckError),
    /// a compared `--olean` run's own reject: why (`fallbackOnly`,
    /// `foreignConstant`)
    CompareWhy(Vec<u32>),
    /// a compared `--olean` run's solution imports its challenge: the solution,
    /// the challenge
    NotSolution(Name, Name),
    /// a module name of the command line that is spelled right but not a
    /// `safe_mod_name`: why (`files::mod_name_rejected`)
    ModNameRejected(Vec<u32>),
}

/// con-leche: ConLeche/Driver/CheckMain.lean:32-40 ConLeche.CheckError.exitCode
/// The cited three codes, plus the port's fourth constructor (`Native`, a
/// machine-word limit): a DECLINE, exit 2, as "not implemented" is.  Never 0.
pub fn exit_code(e: &CheckError) -> u8 {
    match e {
        CheckError::NotImplemented(_) => 2,
        CheckError::Invalid(_) => 1,
        CheckError::Internal(_) => 3,
        CheckError::Native(_) => 2,
    }
}

/// con-leche: ConLeche/Driver/CheckPool.lean:214-216 poolName
/// The worker count a run reports and the pool spawns: `max 1 (min jobs m)`.
pub fn workers_for(jobs: u64, m: usize) -> usize {
    let j = jobs as usize;
    let w = if j < m { j } else { m };
    if w < 1 {
        1
    } else {
        w
    }
}

/// con-leche: ConLeche/Driver/CheckPool.lean:130-138 runAt
/// **A job of the check phase**: `checker::run_job` at a record position, on
/// the frozen tier, from `checker::worker_state` of the driver's pins, with
/// the solution a compared run's challenge is checked with.
pub struct JobStep<'a> {
    /// the frozen persistent tier
    pub tier: &'a PersTier,
    /// the check mode
    pub mode: &'a CheckMode,
    /// the interned `Nat`-operation pins
    pub pins: &'a Vec<INatOpPinSet>,
    /// the driver's pin handles, which every worker's state copies
    pub apins: &'a Pins,
    /// the solution (a compared run's challenge), or none
    pub sol: Option<&'a Solution>,
    /// the records
    pub ds: &'a Vec<IDeclaration>,
}

/// con-leche: ConLeche/Driver/CheckPool.lean:130-138 runAt
impl<'a, F: CheckerFs> Step<F, AState> for JobStep<'a> {
    /// con-leche: ConLeche/Driver/CheckPool.lean:130-138 runAt
    /// A worker's state: a frozen store over the tier, the driver's pins.
    fn init(&self) -> AState {
        checker::worker_state(self.apins)
    }

    /// con-leche: ConLeche/Driver/CheckPool.lean:130-138 runAt
    /// The record's job at its position, with the solution.
    fn step(&self, _fs: &F, s: &mut AState, k: usize) -> Result<(), (CheckError, u64)> {
        checker::run_job(self.tier, s, self.mode, self.pins, self.sol, self.ds, k as u64)
    }

    /// con-leche: ConLeche/Driver/CheckPool.lean:103-107 jobLabel
    fn view<'b>(&'b self, s: &'b AState) -> (&'b PersTier, &'b EStore, &'b Vec<IDeclaration>, usize) {
        (self.tier, &s.store, self.ds, 0)
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:122-137 oleanJobRun
/// **One job of an `.olean` run**, from the module region the worker kept
/// (`cache`): a theorem whose value is still in its file (`.thmDecl cv (.bvar
/// code)`, a reference) reads it into the worker's scratch tier and is checked
/// with it in place, any other record as it stands.  The value goes with the
/// tier when the job ends.  The read is inside the job's bracket
/// (`enter_record` … `leave_record`, `stream_index::record_job`'s), so that what
/// it interns is the job's.  Upstream's `sp : Roots` (the closure's resolved
/// roots) is the lookup without its map here (`files::find_module`'s note).
pub fn olean_job<F: CheckerFs>(
    fs: &F,
    tier: &PersTier,
    w: &mut AState,
    cache: &mut ValueCache,
    mode: &CheckMode,
    pins: &Vec<INatOpPinSet>,
    ds: &Vec<IDeclaration>,
    pk: &OleanPins,
    values: &Vec<ModRef>,
    sp: &Roots,
    sol: Option<&Solution>,
    k: usize,
) -> Result<(), (CheckError, u64)> {
    let ku = k as u64;
    if k >= ds.len() {
        return checker::run_job(tier, w, mode, pins, sol, ds, ku);
    }
    match &ds[k] {
        IDeclaration::ThmDecl(cv, v) => {
            // a theorem's value is a reference only if its handle is a `bvar`: the
            // store's projection reads the bvar table at the handle's slot whatever
            // its tag
            let code: Option<u64> = if v.tag() == ETAG_BVAR { w.store.view_bvar(tier, v) } else { None };
            match code {
                None => checker::run_job(tier, w, mode, pins, sol, ds, ku),
                Some(code) => {
                    enter_record(w);
                    let r = match records::read_value(fs, pk, tier, &mut w.store, sp, values, cache, code) {
                        Err(e) => Err((e, ku)),
                        Ok(v) => {
                            let pd = IDeclaration::ThmDecl(env::i_constant_val_dup(cv), v);
                            match stream_index::record_check(tier, w, mode, pins, sol, ku, &pd) {
                                Err(e) => Err((e, ku)),
                                Ok(()) => Ok(()),
                            }
                        }
                    };
                    leave_record(w);
                    r
                }
            }
        }
        _ => checker::run_job(tier, w, mode, pins, sol, ds, ku),
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:122-137 oleanJobRun
/// **A job of an `.olean` run's check phase**: `olean_job` at position
/// `start + k`, on the frozen tier, from `checker::worker_state` of the driver's
/// pins and the region `seed` kept (con-leche's `OleanWorker`, `cache := seed`):
/// none but at a module's worker, whose home's read kept its region.  `start` is
/// 0 but at a module's worker, whose context's records are no jobs.
pub struct OleanJobStep<'a> {
    /// the frozen persistent tier
    pub tier: &'a PersTier,
    /// the check mode
    pub mode: &'a CheckMode,
    /// the interned `Nat`-operation pins
    pub pins: &'a Vec<INatOpPinSet>,
    /// the driver's pin handles, which every worker's state copies
    pub apins: &'a Pins,
    /// the records
    pub ds: &'a Vec<IDeclaration>,
    /// the reader's pins
    pub pk: &'a OleanPins,
    /// the modules a theorem's value is read from
    pub values: &'a Vec<ModRef>,
    /// the lookup the values are read through
    pub sp: &'a Roots,
    /// the solution a compared run's challenge is checked with
    pub sol: Option<&'a Solution>,
    /// the position of job 0 among the records
    pub start: usize,
    /// the region every worker starts from
    pub seed: &'a ValueCache,
}

/// con-leche: ConLeche/Driver/CheckMain.lean:122-137 oleanJobRun
impl<'a, F: CheckerFs> Step<F, (AState, ValueCache)> for OleanJobStep<'a> {
    /// con-leche: ConLeche/Driver/CheckMain.lean:122-137 oleanJobRun
    /// A worker's state: a frozen store over the tier, the driver's pins, the
    /// region the seed kept, shared.
    fn init(&self) -> (AState, ValueCache) {
        (checker::worker_state(self.apins), records::value_cache_dup(self.seed))
    }

    /// con-leche: ConLeche/Driver/CheckMain.lean:122-137 oleanJobRun
    /// The record's job at position `start + k`.
    fn step(&self, fs: &F, s: &mut (AState, ValueCache), k: usize) -> Result<(), (CheckError, u64)> {
        olean_job(fs, self.tier, &mut s.0, &mut s.1, self.mode, self.pins, self.ds, self.pk, self.values, self.sp, self.sol, self.start + k)
    }

    /// con-leche: ConLeche/Driver/CheckPool.lean:103-107 jobLabel
    fn view<'b>(&'b self, s: &'b (AState, ValueCache)) -> (&'b PersTier, &'b EStore, &'b Vec<IDeclaration>, usize) {
        (self.tier, &s.0.store, self.ds, self.start)
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
/// **The theorems' values of an `.olean` run**, each still in its file: what the
/// axioms' check reads them through (`ValueSource`), and what says, of a record
/// whose check declined, whether it uses `sorryAx` (`UsedConsts`).
pub struct OleanValues<'a, F: CheckerFs> {
    /// the file operations
    pub fs: &'a F,
    /// the reader's pins
    pub pk: &'a OleanPins,
    /// the modules a theorem's value is read from
    pub values: &'a Vec<ModRef>,
    /// the lookup the values are read through
    pub sp: &'a Roots,
    /// the region of the module read last
    pub cache: ValueCache,
}

/// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
/// The values, no region read yet.
pub fn olean_values<'a, F: CheckerFs>(fs: &'a F, pk: &'a OleanPins, values: &'a Vec<ModRef>, sp: &'a Roots) -> OleanValues<'a, F> {
    OleanValues { fs, pk, values, sp, cache: records::value_cache_empty() }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
impl<'a, F: CheckerFs> ValueSource for OleanValues<'a, F> {
    /// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
    /// A reference's value read from its file, any other as it stands.
    fn value(&mut self, pers: &PersTier, st: &mut AState, v: &EIdx) -> Result<EIdx, CheckError> {
        match lazy::value_code(pers, &st.store, v) {
            None => Ok(v.dup2()),
            Some(code) => records::read_value(self.fs, self.pk, pers, &mut st.store, self.sp, self.values, &mut self.cache, code),
        }
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:101-105 usedOf
/// Deviation: upstream keeps what the theorems' files say of their values
/// (`OleanRead.thmUses`) to the end of the run; here the merged constants are
/// dropped before the pool, and the one value asked about is read again.
impl<'a, F: CheckerFs> UsedConsts for OleanValues<'a, F> {
    /// con-leche: ConLeche/Driver/CheckMain.lean:101-105 usedOf
    fn used_consts(&self, pers: &PersTier, st: &mut AState, d: &IDeclaration) -> Result<Vec<NIdx>, CheckError> {
        let mut c = records::value_cache_empty();
        match records::fill_record(self.fs, self.pk, pers, &mut st.store, self.sp, self.values, &mut c, d) {
            Err(e) => Err(e),
            Ok(d2) => nat_op_ground::decl_used_consts(pers, st, &d2),
        }
    }
}

/// con-leche: none — `filterMap parseModName`, over handles
/// **The names, interned**, each from the state the last left; the first
/// failure.
pub fn intern_names(pers: &PersTier, st: &mut AState, ns: &Vec<Name>) -> Result<Vec<NIdx>, CheckError> {
    let mut out: Vec<NIdx> = Vec::new();
    let mut i = 0usize;
    while i < ns.len() {
        match monad::intern_name(pers, st, &ns[i]) {
            Err(e) => return Err(e),
            Ok(h) => out.push(h),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Driver/Cli.lean:321-323 Args.rootConstants
/// The constants to start from, interned: none where none is named (every
/// constant of the closure).
pub fn intern_consts(pers: &PersTier, st: &mut AState, cs: &Vec<Name>) -> Result<Option<Vec<NIdx>>, CheckError> {
    if cs.len() == 0 {
        return Ok(None);
    }
    match intern_names(pers, st, cs) {
        Err(e) => Err(e),
        Ok(c) => Ok(Some(c)),
    }
}

/// con-leche: ConLeche/Driver/Run.lean:74-102 checkDeclsIO
/// con-leche: ConLeche/Driver/CheckPool.lean:218-246 checkPool
/// **The check phase**: the stream's index, built once from the records alone
/// (`stream_index::build_index`), the tier frozen with it, every record's job
/// on the worker map with the solution `sol`, the tier thawed.  On `Ok` the
/// thawed index, once the axioms' check passed too (`axiom_rule`).
pub fn check_phase<I: CheckerIo>(
    io: &mut I,
    pers: &PersTier,
    st: &mut AState,
    cfg: &Config,
    ipins: &Vec<INatOpPinSet>,
    sol: Option<&Solution>,
    ds: &Vec<IDeclaration>,
    jobs: u64,
    file_records: usize,
    synthesised: u64,
) -> Result<IStreamIndex, (CheckError, u64)> {
    io.index_starts();
    let ix = match stream_index::build_index(pers, st, stream_index::stream_index_empty(), ds, 0) {
        Err(e) => return Err(e),
        Ok(ix) => ix,
    };
    io.parse_done(pers, &st.store, ds.len(), file_records, synthesised);
    let n = ds.len();
    let workers = workers_for(jobs, n);
    io.check_starts(n, workers);
    let tier: PersTier = checker::freeze_tier(&mut st.store, ix);
    let r = {
        let step = JobStep { tier: &tier, mode: &cfg.mode, pins: ipins, apins: &st.pins, sol, ds };
        io.par_map_workers(&step, n, workers)
    };
    let ix: IStreamIndex = checker::thaw_tier(&mut st.store, tier);
    match r {
        Ok(()) => {
            io.check_done(n, &None);
            // ConRon.MainTheorem.Stages: hrule
            match axiom_rule(&mut StoredValues, pers, st, cfg.allow_axioms, ipins, ds) {
                Err(e) => Err(e),
                Ok(()) => Ok(ix),
            }
        }
        Err((e, pos)) => {
            io.check_done(n, &Some(pos));
            Err((e, pos))
        }
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:158-182 checkOleansG
/// **The check phase of an `.olean` run**: `check_phase` with every record's job
/// `olean_job` (`OleanJobStep` from 0), a theorem's value read from its file
/// through the lookup `sp`, by the axioms' check too (con-leche's
/// `checkClosureG`).
pub fn check_phase_olean<I: CheckerIo>(
    io: &mut I,
    pers: &PersTier,
    st: &mut AState,
    cfg: &Config,
    ipins: &Vec<INatOpPinSet>,
    ds: &Vec<IDeclaration>,
    pk: &OleanPins,
    values: &Vec<ModRef>,
    sp: &Roots,
    sol: Option<&Solution>,
    jobs: u64,
    file_records: usize,
    synthesised: u64,
) -> Result<IStreamIndex, (CheckError, u64)> {
    io.index_starts();
    let ix = match stream_index::build_index(pers, st, stream_index::stream_index_empty(), ds, 0) {
        Err(e) => return Err(e),
        Ok(ix) => ix,
    };
    io.parse_done(pers, &st.store, ds.len(), file_records, synthesised);
    let n = ds.len();
    let workers = workers_for(jobs, n);
    io.check_starts(n, workers);
    let tier: PersTier = checker::freeze_tier(&mut st.store, ix);
    let seed = records::value_cache_empty();
    let r = {
        let step = OleanJobStep { tier: &tier, mode: &cfg.mode, pins: ipins, apins: &st.pins, ds, pk, values, sp, sol, start: 0, seed: &seed };
        io.par_map_workers(&step, n, workers)
    };
    let ix: IStreamIndex = checker::thaw_tier(&mut st.store, tier);
    match r {
        Ok(()) => {
            io.check_done(n, &None);
            // ConRon.MainTheorem.Stages: hrule
            let mut src = olean_values(&*io, pk, values, sp);
            match axiom_rule(&mut src, pers, st, cfg.allow_axioms, ipins, ds) {
                Err(e) => Err(e),
                Ok(()) => Ok(ix),
            }
        }
        Err((e, pos)) => {
            io.check_done(n, &Some(pos));
            Err((e, pos))
        }
    }
}

/// con-leche: none — the pin list, which con-leche's driver does not have to
/// make (it passes `natOpPinSets`): the embedded text, decoded by the verified
/// decoder (`pins_decode::decode_embedded`).  A failure (a text
/// `scripts/gen-pins.sh` did not write) is noted, and `None`.
pub fn embedded_pins<F: WorkerNotes>(fs: &F) -> Option<Vec<NatOpPinSet>> {
    match pins_decode::decode_embedded() {
        Err(e) => {
            fs.worker_note(&WorkerNote::EmbeddedPins(e));
            None
        }
        Ok(ps) => Some(ps),
    }
}

/// con-leche: ConLeche/Driver/Cli.lean:325-552 runArgs
/// The worker count: `--jobs=<n>`, or the instance's hardware default.
pub fn jobs_for_run<I: CheckerIo>(io: &mut I, a: &Args) -> u64 {
    match a.jobs {
        Some(n) => n,
        None => io.hardware_jobs(),
    }
}

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unknown constant sorryAx"`, as code points.
pub const M_UNKNOWN_SORRY: [u32; 24] = [
    117, 110, 107, 110, 111, 119, 110, 32, 99, 111, 110, 115, 116, 97, 110, 116, 32, 115, 111,
    114, 114, 121, 65, 120,
];

/// con-leche: ConLeche/Driver/CheckMain.lean:225-226 undeclaredSorry
/// The error at a constant no record declares before its use.
pub fn undeclared_sorry() -> CheckError {
    CheckError::Invalid(code_points(&M_UNKNOWN_SORRY))
}

/// con-leche: ConLeche/Driver/CheckMain.lean:228-236 checkFailure
/// The cited `(uses d).contains sorryAxName`.
pub fn uses_sorry_ax<U: UsedConsts>(uses: &U, pers: &PersTier, st: &mut AState, sa: &NIdx, d: &IDeclaration) -> Result<bool, CheckError> {
    match uses.used_consts(pers, st, d) {
        Err(e) => Err(e),
        Ok(us) => Ok(env::nidx_vec_contains(&us, sa)),
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:228-236 checkFailure
/// The cited `(ds.extract 0 n).any declaresSorry`.
pub fn sorry_declared_before(sa: &NIdx, ds: &Vec<IDeclaration>, n: usize) -> bool {
    let mut i = 0usize;
    while i < n && i < ds.len() {
        if declares_sorry(sa, &ds[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Driver/CheckMain.lean:228-236 checkFailure
/// **A failed check's error**: a decline at a record that uses a `sorryAx` no
/// earlier record declares is a reject.  The check of one record cannot tell a
/// declared `sorryAx`, an unsupported feature, from an unknown constant: a
/// declared one is not stored either, unless the run allows axioms.  `uses`:
/// what a record mentions; where that cannot be read, the check's error stands.
pub fn check_failure<U: UsedConsts>(uses: &U, pers: &PersTier, st: &mut AState, ds: &Vec<IDeclaration>, e: CheckError, i: u64) -> CheckError {
    match &e {
        CheckError::NotImplemented(_) => (),
        _ => return e,
    }
    let k = i as usize;
    if k >= ds.len() {
        return e;
    }
    match pins::pin_sorry_ax(st) {
        Err(_) => e,
        Ok(sa) => match uses_sorry_ax(uses, pers, st, &sa, &ds[k]) {
            Ok(true) => {
                if sorry_declared_before(&sa, ds, k) {
                    e
                } else {
                    undeclared_sorry()
                }
            }
            _ => e,
        },
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:243-298 verdictG
/// A check phase's answer as the verdict reads it: a failure's error through
/// `check_failure`.  Its own step, before the verdict, as `uses` may read files
/// through the instance the verdict hands the heap to.
pub fn settled<U: UsedConsts>(uses: &U, pers: &PersTier, st: &mut AState, ds: &Vec<IDeclaration>, r: Result<IStreamIndex, (CheckError, u64)>) -> Result<IStreamIndex, (CheckError, u64)> {
    match r {
        Ok(ix) => Ok(ix),
        Err((e, i)) => Err((check_failure(uses, pers, st, ds, e, i), i)),
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry
/// **The first record of a challenge that uses `sorryAx` before it is
/// declared**: no hole, but a use of an unknown constant.
pub fn first_undeclared_sorry<U: UsedConsts>(uses: &U, pers: &PersTier, st: &mut AState, ds: &Vec<IDeclaration>) -> Result<Option<usize>, CheckError> {
    match pins::pin_sorry_ax(st) {
        Err(e) => Err(e),
        Ok(sa) => first_undeclared_sorry_go(uses, pers, st, &sa, ds),
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry
/// The walk; `sa`: `sorryAx`'s name.
pub fn first_undeclared_sorry_go<U: UsedConsts>(uses: &U, pers: &PersTier, st: &mut AState, sa: &NIdx, ds: &Vec<IDeclaration>) -> Result<Option<usize>, CheckError> {
    let mut i = 0usize;
    while i < ds.len() {
        if declares_sorry(sa, &ds[i]) {
            return Ok(None);
        }
        match uses_sorry_ax(uses, pers, st, sa, &ds[i]) {
            Err(e) => return Err(e),
            Ok(true) => return Ok(Some(i)),
            Ok(false) => (),
        }
        i += 1;
    }
    Ok(None)
}

/// con-leche: ConLeche/Cached/Config.lean:44-48 axiomNote
/// The cited `found`: whether a record of `ds` is a non-standard axiom, asked
/// where the run allows them.  A failure to tell counts as one.
pub fn axioms_found(cfg: &Config, st: &mut AState, ds: &Vec<IDeclaration>) -> bool {
    if !cfg.allow_axioms {
        return false;
    }
    let mut i = 0usize;
    while i < ds.len() {
        match non_std_axiom(st, &ds[i]) {
            Ok(false) => (),
            _ => return true,
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Driver/CheckMain.lean:243-298 verdictG
/// **The verdict**: the accept line (the FILE's record count, which nothing the
/// preparation does moves, and whether it declares non-standard axioms, `found`)
/// and 0, or the failure line and its exit code; the heap goes to the instance
/// (con-leche task #336).
pub fn verdict_of<I: CheckerIo>(
    io: &mut I,
    pers: &PersTier,
    st: AState,
    ds: Vec<IDeclaration>,
    verdict: Result<IStreamIndex, (CheckError, u64)>,
    file_records: usize,
    found: bool,
) -> u8 {
    match verdict {
        Ok(ix) => {
            io.note(&Note::Accepted(file_records as u64, found));
            io.keep_heap(st, ds, Some(ix));
            0
        }
        Err((e, i)) => {
            let c = exit_code(&e);
            io.verdict_failure(pers, &st.store, &ds, &e, i);
            io.keep_heap(st, ds, None);
            c
        }
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
/// **The check of one lean4export file**, step for step: the reserved pins,
/// the heartbeat's first line, the prelude, the streaming parse over the
/// file's reads, the preparation and its receipt, the pin list, the pin walk,
/// the check phase, the verdict; the exit code.  The verdict path hands the
/// heap to the instance (`keep_heap`) rather than freeing it (con-leche task
/// #336).
pub fn check_main<I: CheckerIo>(io: &mut I, a: &Args, file: &Vec<u32>) -> u8 {
    let mut st = AState::empty();
    let pers = PersTier::empty();
    // ConRon.MainTheorem.Stages: h1
    match pins::intern_reserved_pins(&pers, &mut st) {
        Err(e) => {
            io.note(&Note::ReservedPins(e));
            return 3;
        }
        Ok(()) => (),
    }
    io.read_starts(&a.progress, file);
    // ConRon.MainTheorem.Stages: h2
    let prelude_ix = match prelude::builtin_prelude_e(&pers, &mut st) {
        Err((e, line)) => {
            io.note(&Note::Prelude(e, line));
            return 3;
        }
        Ok(p) => p,
    };
    // ConRon.MainTheorem.Stages: hreads, h3
    let (read, err) = {
        let mut src = FileChunks { fs: &*io, path: file, off: 0, reads: 0, err: None };
        let read = export_c::parse_source(&pers, &mut st, &mut src);
        (read, src.err)
    };
    match err {
        Some(m) => {
            io.note(&Note::ReadFailed(str_copy(file), m));
            return 3;
        }
        None => (),
    }
    let parsed = match read {
        Err((e, line)) => {
            let c = exit_code(&e);
            io.note(&Note::Parse(e, line, str_copy(file)));
            return c;
        }
        Ok(p) => p,
    };
    let file_records = parsed.decls.len();
    let found = axioms_found(&a.config, &mut st, &parsed.decls);
    // ConRon.MainTheorem.Stages: h4
    let prepared = match prepare::prepare_d(&pers, &mut st, prelude_ix, parsed.decls, &DeclUsedConsts) {
        Err(e) => {
            let c = exit_code(&e);
            io.note(&Note::Frontend(e));
            return c;
        }
        Ok(p) => p,
    };
    if prepared.hoisted.len() > 0 {
        io.hoisted(&pers, &st.store, &prepared.hoisted);
    }
    // ConRon.MainTheorem.Stages: hpins
    let pins: Vec<NatOpPinSet> = match embedded_pins(&*io) {
        None => return 3,
        Some(ps) => ps,
    };
    // ConRon.MainTheorem.Stages: h5
    let ipins = match checker::intern_all_pins(&pers, &mut st, &pins, &a.config) {
        Err(e) => {
            let c = exit_code(&e);
            io.note(&Note::Frontend(e));
            return c;
        }
        Ok(p) => p,
    };
    let jobs: u64 = jobs_for_run(io, a);
    // ConRon.MainTheorem.Stages: h6, h7, h8
    let verdict = check_phase(io, &pers, &mut st, &a.config, &ipins, None, &prepared.decls, jobs, file_records, prepared.synthesised);
    let verdict = settled(&DeclUsedConsts, &pers, &mut st, &prepared.decls, verdict);
    verdict_of(io, &pers, st, prepared.decls, verdict, file_records, found)
}

/// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
/// The failure of an `.olean` read: its line, and its exit code.
pub fn oleans_failed<I: CheckerIo>(io: &mut I, e: CheckError, line: u64, roots: &Vec<Name>) -> u8 {
    let c = exit_code(&e);
    io.note(&Note::OleanRead(e, line, name_vec_dup(roots)));
    c
}

/// con-leche: none — a list of names, copied
pub fn name_vec_dup(ns: &Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    let mut i = 0usize;
    while i < ns.len() {
        out.push(name::dup(&ns[i]));
        i += 1;
    }
    out
}

/// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
/// con-leche: ConLeche/Driver/CheckMain.lean:88-99 readInputG
/// **The check of the closure of root modules** (`--olean`): `check_main` with
/// the stream's parse replaced by the roots interned and the `.olean` reader
/// over the lookup `sp` (`records::read_oleans`, the constants `cs` or the whole
/// closure), the preparation reading what a theorem mentions off the read
/// (`prepare_d` at the `OleanRead`), and every theorem's job reading its value
/// from its file (`check_phase_olean`).  The read's records leave it before the
/// preparation, and its merged constants after it, before the pool.
pub fn check_oleans<I: CheckerIo>(io: &mut I, a: &Args, roots: &Vec<Name>, cs: &Vec<Name>, sp: &Roots) -> u8 {
    let mut st = AState::empty();
    let pers = PersTier::empty();
    // ConRon.MainTheorem.Stages: h1
    match pins::intern_reserved_pins(&pers, &mut st) {
        Err(e) => {
            io.note(&Note::ReservedPins(e));
            return 3;
        }
        Ok(()) => (),
    }
    io.oleans_read_starts(&a.progress, roots);
    // ConRon.MainTheorem.Stages: h2
    let prelude_ix = match prelude::builtin_prelude_e(&pers, &mut st) {
        Err((e, line)) => {
            io.note(&Note::Prelude(e, line));
            return 3;
        }
        Ok(p) => p,
    };
    // ConRon.MainTheorem.Stages: hroots
    let rs = match intern_names(&pers, &mut st, roots) {
        Err(e) => return oleans_failed(io, e, 0, roots),
        Ok(rs) => rs,
    };
    let consts: Option<Vec<NIdx>> = match intern_consts(&pers, &mut st, cs) {
        Err(e) => return oleans_failed(io, e, 0, roots),
        Ok(c) => c,
    };
    // ConRon.MainTheorem.Stages: h3
    io.read_notes_begin(&a.progress);
    let read = records::read_oleans(&*io, &pers, &mut st.store, sp, &rs, &consts, false, false);
    io.read_notes_end();
    let mut rd = match read {
        Err((e, line)) => return oleans_failed(io, e, line, roots),
        Ok(rd) => rd,
    };
    let file_records = rd.decls.len();
    let found = axioms_found(&a.config, &mut st, &rd.decls);
    let decls = core::mem::replace(&mut rd.decls, Vec::new());
    // ConRon.MainTheorem.Stages: h4 (what a theorem mentions, off the read)
    let prepared = match prepare::prepare_d(&pers, &mut st, prelude_ix, decls, &rd) {
        Err(e) => {
            let c = exit_code(&e);
            io.note(&Note::Frontend(e));
            return c;
        }
        Ok(p) => p,
    };
    // what the check keeps of the read: the reader's pins and the values' modules
    let OleanRead { decls: _, values, merged: _, homes: _, pins: pk, value_codes } = rd;
    if prepared.hoisted.len() > 0 {
        io.hoisted(&pers, &st.store, &prepared.hoisted);
    }
    // ConRon.MainTheorem.Stages: hother — the values no check reads, read once
    // (upstream task #651): a malformed one fails the run
    match records::read_other_values(&*io, &pk, &pers, &mut st.store, sp, &values, &mut records::value_cache_empty(), &prepared.decls, &value_codes) {
        Err(e) => {
            let c = exit_code(&e);
            io.note(&Note::OtherValues(e));
            return c;
        }
        Ok(()) => (),
    }
    // ConRon.MainTheorem.Stages: hpins
    let pins: Vec<NatOpPinSet> = match embedded_pins(&*io) {
        None => return 3,
        Some(ps) => ps,
    };
    // ConRon.MainTheorem.Stages: h5
    let ipins = match checker::intern_all_pins(&pers, &mut st, &pins, &a.config) {
        Err(e) => {
            let c = exit_code(&e);
            io.note(&Note::Frontend(e));
            return c;
        }
        Ok(p) => p,
    };
    let jobs: u64 = jobs_for_run(io, a);
    // ConRon.MainTheorem.Stages: h6, h7, h8
    let verdict = check_phase_olean(io, &pers, &mut st, &a.config, &ipins, &prepared.decls, &pk, &values, sp, None, jobs, file_records, prepared.synthesised);
    let verdict = settled(&olean_values(&*io, &pk, &values, sp), &pers, &mut st, &prepared.decls, verdict);
    verdict_of(io, &pers, st, prepared.decls, verdict, file_records, found)
}
