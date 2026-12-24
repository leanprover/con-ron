//! `checker_io` — con-leche's `CheckerIO` class as two traits (DESIGN.md §3.9,
//! task #171).
//!
//! con-leche writes its driver once over the class `CheckerIO m`
//! (`ConLeche/Frontend/CheckerIO.lean`) and runs it at `IO` (the binary) and at
//! `ModelIO` (the model the main theorems are stated in).  The port writes its
//! driver (`crate::driver`) once over these traits: `crates/con-ron`'s `StdIo`
//! is the binary's instance, and the main theorems (`proof/ConRon/MainTheorem.lean`)
//! are about the model instance (`MainTheorem/Model.lean`, con-ron's `ModelIO`):
//! file operations from a snapshot, every escape's answer an oracle's.
//!
//! * `CheckerFs` — the file operations, `&self`: in the Aeneas model a pure
//!   function of the instance, and the premise on them holds at every state, so
//!   no escape can change what they see; and the `.olean` read's two
//!   heartbeat notifications.
//! * `Step` — a job of the worker map: a worker's first state and one step,
//!   which may read files through the instance.
//! * `CodeStep` — a job of the code map (`--olean --modular`'s modules): an exit
//!   code at a position, from the instance's file operations and its
//!   `WorkerNotes`, the lines of a module's worker.
//! * `CheckerIo` — the worker map, the code map and the escapes.  An escape that ANSWERS a
//!   value the run goes on with (the help's exit code, the hardware thread
//!   count, the scheduler's exit code) is `&mut self`, so that the model
//!   claims nothing about its answer (`liftIO`'s "any outcome"); a notification
//!   (answer `()`) is `&self`, and so is `worker_copies` (§3.9).  Two traits: Aeneas
//!   rejects mutually recursive trait declarations (`Step` bounded by
//!   `CheckerIo`, whose method is bounded by `Step`).
//!
//! `FileChunks` is the stream's reader over the file operations: the core's
//! `export_c::ChunkSource` over `(&F, path, offset)`, so the stream parse
//! (`export_c::parse_source`) and its Theorem 2 stay as they are.

use crate::arena::env::IDeclaration;
use crate::arena::handle::NIdx;
use crate::arena::justify::Solution;
use crate::arena::monad::AState;
use crate::arena::store::EStore;
use crate::arena::store::PersTier;
use crate::arena::stream_index::IStreamIndex;
use crate::driver::cli::Args;
use crate::driver::cli::Bad;
use crate::driver::check_main::Note;
use crate::frontend::export_c::ChunkSource;
use crate::frontend::export_c::CHUNK_SIZE;
use crate::frontend::modular::worker::WorkerRead;
use crate::frontend::olean::spec::ImportRec;
use crate::frontend::pace::Pace;
use crate::kernel::core_types::CheckError;
use crate::kernel::name::Name;

/// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
/// **The checker's file operations**: the class's operations a run reads files
/// with, and the `.olean` read's heartbeat, two of the `liftIO` actions upstream
/// hands the class (notifications: they change nothing a read returns).  A
/// failure is the operation's message, rendered by the instance.
pub trait CheckerFs {
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// whether the path names something (a file, a directory)
    fn path_exists(&self, p: &Vec<u32>) -> Result<bool, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// whether the path names a directory (through symbolic links)
    fn is_dir(&self, p: &Vec<u32>) -> Result<bool, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// the path with every symbolic link resolved, absolute
    fn real_path(&self, p: &Vec<u32>) -> Result<Vec<u32>, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// a regular file's bytes
    fn read_bin_file(&self, p: &Vec<u32>) -> Result<Vec<u8>, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// A positional read: the bytes of the file at `p` from `off` up to
    /// `off + len` or the end of the file, whichever comes first.  Deviation:
    /// the class opens a handle (`openRead`) and reads it forward (`read`),
    /// since Lean's handles have no positional read; Rust's do, so this read
    /// keeps no state, and the reads `foldReads` makes, at `0, csz, 2·csz, …`,
    /// are the handle's in order.
    fn read_range(&self, p: &Vec<u32>, off: u64, len: u64) -> Result<Vec<u8>, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// the size of a regular file in bytes
    fn file_size(&self, p: &Vec<u32>) -> Result<u64, Vec<u32>>;
    /// con-leche: ConLeche/Frontend/Olean/Progress.lean:42-48 ReadNotes.say
    /// `CheckerIO.liftIO (n.say line)`: one line of the read's heartbeat, the
    /// instance's notes.  Changes nothing a read returns.
    fn read_notes_say(&self, line: &Vec<u32>);
    /// con-leche: ConLeche/Frontend/Olean/Progress.lean:50-60 ReadNotes.moduleLoaded
    /// `CheckerIO.liftIO (n.moduleLoaded total size)`: a module of `total` is
    /// loaded, with `size` constants.  Changes nothing a read returns.
    fn read_notes_module_loaded(&self, total: u64, size: u64);
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
/// **A job of the worker map** (`parMapWorkers`'s `init` and `f`): a worker's
/// first state, and one step at a position, from the worker's state, which it
/// may read files through.  `view` is for the instance's per-job heartbeat
/// line and is in no contract.
pub trait Step<F: CheckerFs, S> {
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// A worker's state before its first job.
    fn init(&self) -> S;
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// The job at position `k`, on the worker's state.
    fn step(&self, fs: &F, s: &mut S, k: usize) -> Result<(), (CheckError, u64)>;
    /// con-leche: ConLeche/Driver/CheckPool.lean:104-114 jobLabel
    /// What the heartbeat reads a job's label off: the tier, the worker's
    /// store, the records, and the position of job 0 among them.
    fn view<'a>(&'a self, s: &'a S) -> (&'a PersTier, &'a EStore, &'a Vec<IDeclaration>, usize);
}

/// con-leche: ConLeche/Driver/Modular.lean:74-79 modularStep
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::CodeStep_refines, then delete this line
/// **A job of the code map** (`parMapWorkers` at a stateless step that never
/// fails, as `--olean --modular`'s): the exit code of the job at position `k`,
/// which may read files and notify through the instance.
pub trait CodeStep<F> {
    /// con-leche: ConLeche/Driver/Modular.lean:74-79 modularStep
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::code_refines, then delete this line
    /// The job at position `k`, to its exit code.
    fn code(&self, fs: &F, k: usize) -> u8;
}

/// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::WorkerNotes_refines, then delete this line
/// **A module worker's lines** (`checkModuleG`'s `diagLine`s and `outLine`s), as
/// structured events: the notifications of a worker that may run inside the
/// code map, where it has the instance's file operations and these, nothing
/// else.  The instance renders each in the binary's words.
pub trait WorkerNotes {
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::worker_note_refines, then delete this line
    /// A line of the worker that reads no store.
    fn worker_note(&self, n: &WorkerNote);
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::module_starts_refines, then delete this line
    /// A module's worker, the run's one check, starts: the heartbeat at `pace`.
    fn module_starts(&self, pace: &Pace, m: &Name);
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::worker_read_done_refines, then delete this line
    /// A module's worker, the run's one check, has read what it checks: the
    /// heartbeat's lines about it, at `pace`.
    fn worker_read_done(&self, pace: &Pace, m: &Name, w: &WorkerRead);
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::worker_hoisted_refines, then delete this line
    /// The ground hoist's receipt, the module named unless it is the run's one
    /// check (`who`).
    fn worker_hoisted(&self, who: &Option<Name>, pers: &PersTier, ar: &EStore, names: &Vec<NIdx>);
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::worker_verdict_failure_refines, then delete this line
    /// The failure line, the module named unless it is the run's one check.
    fn worker_verdict_failure(&self, who: &Option<Name>, pers: &PersTier, ar: &EStore, ds: &Vec<IDeclaration>, e: &CheckError, i: u64, verified: bool);
    /// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::worker_copies_refines, then delete this line
    /// After a compare worker's accept: its copies (`copyRecs` over the imports
    /// `x` the run added), one line each (`copyLine`), the module named unless
    /// it is the run's one check; the error that kept the lines from being made.
    fn worker_copies(&self, who: &Option<Name>, m: &Name, pers: &PersTier, st: &mut AState, x: &Vec<ImportRec>, w: &WorkerRead) -> Option<CheckError>;
}

/// con-leche: ConLeche/Driver/Worker.lean:390-439 checkModuleG
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::WorkerNote_refines, then delete this line
/// **A worker's line that reads no store**; `bool` is the mode (`true`:
/// `--verified`).
pub enum WorkerNote {
    /// a step of the worker failed: the module, the error
    Failed(Name, CheckError, bool),
    /// the embedded pin text did not decode
    EmbeddedPins(CheckError),
    /// the accept line: the module unless it is the run's one check, the own
    /// records' count
    Accepted(Option<Name>, u64, bool),
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
/// **The checker's IO**: the file operations, the worker map and the escapes.
/// What a run prints goes through the notifications as structured events, and
/// the instance renders them.
pub trait CheckerIo: CheckerFs + WorkerNotes + Sized + Sync {
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:163-222 CheckerIO
    /// **The worker map** (`parMapWorkers`): `st`'s jobs at `0..n` on `workers`
    /// workers, each from `st.init()` and stepping through the jobs it claims in
    /// increasing order; the first failure in position order, or `Ok`.  Its
    /// contract is `PoolSound` (`Refine2/Checker/Jobs.lean`'s `ParallelAll`, for
    /// every `Step`); the per-job heartbeat is the instance's, around each step.
    fn par_map_workers<S: Send, St: Step<Self, S> + Sync>(
        &mut self,
        st: &St,
        n: usize,
        workers: usize,
    ) -> Result<(), (CheckError, u64)>;
    /// con-leche: ConLeche/Driver/Modular.lean:97-143 checkModularG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::par_map_codes_refines, then delete this line
    /// **The code map** (`parMapWorkers` at `modularStep`): `st`'s jobs at
    /// `0..n` on up to `threads` threads, every one run, and their exit codes
    /// in position order; a failure to run them, its message.  Its contract is
    /// `CodesSound` (`proof/ConRon/MainTheorem/Driver.lean`): each answer is the
    /// step's at its position.
    fn par_map_codes<St: CodeStep<Self> + Sync>(&mut self, st: &St, n: usize, threads: usize) -> Result<Vec<u8>, Vec<u32>>;
    /// con-leche: ConLeche/Driver/Cli.lean:325-552 runArgs
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::print_help_refines, then delete this line
    /// `--help`: the help text on stdout; the exit code (3 when the write fails).
    fn print_help(&mut self) -> u8;
    /// con-leche: ConLeche/Driver/Cli.lean:325-552 runArgs
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::run_schedule_refines, then delete this line
    /// con-leche: ConLeche/Driver/Schedule.lean:56-119 scheduleG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::run_schedule_refines, then delete this line
    /// **`--olean --schedule`** (con-leche's `liftIO`): the scheduler's run of
    /// `root`'s closure, one worker process per module, a compared run's
    /// solution `sol`; its exit code.  The verified driver has made the usage
    /// checks; the settings (`a.schedule`, `a.worker_stack`) are the scheduler's
    /// to read.
    fn run_schedule(&mut self, a: &Args, root: &Name, sol: Option<&Name>) -> u8;
    /// con-leche: ConLeche/Driver/Cli.lean:325-552 runArgs
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::hardware_jobs_refines, then delete this line
    /// The `--jobs` default: one worker per hardware thread, capped
    /// (`System.Platform.Internal.getHardwareConcurrency`).
    fn hardware_jobs(&mut self) -> u64;
    /// con-leche: none — con-leche task #336's exit without freeing the heap: the
    /// instance keeps what the run built until the process exits.
    fn keep_heap(&mut self, st: AState, ds: Vec<IDeclaration>, ix: Option<IStreamIndex>);
    /// con-leche: none — con-leche task #336's exit without freeing the heap, for
    /// what a compared run builds besides its store: the solution's records, the
    /// challenge's as prepared, and the solution.
    fn keep_solution(&mut self, ds_s: Vec<IDeclaration>, ds_c: Vec<IDeclaration>, sol: Solution);
    /// con-leche: ConLeche/Driver/Cli.lean:325-552 runArgs
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::usage_refines, then delete this line
    /// A usage error's two lines.
    fn usage(&self, b: &Bad);
    /// con-leche: ConLeche/Driver/CheckMain.lean:71-76 diagLine
    /// A diagnostic or a verdict line that reads no store.
    fn note(&self, n: &Note);
    /// con-leche: ConLeche/Driver/Run.lean:33-36 readStarts
    /// The heartbeat at `pace` starts, with what the run reads.
    fn read_starts(&self, pace: &Pace, path: &Vec<u32>);
    /// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::hoisted_refines, then delete this line
    /// The ground hoist's receipt: the records moved ahead of the pinned `Nat`
    /// operations they ground.
    fn hoisted(&self, pers: &PersTier, ar: &EStore, names: &Vec<NIdx>);
    /// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::index_starts_refines, then delete this line
    /// The index build is about to start (`tIndex`).
    fn index_starts(&self);
    /// con-leche: ConLeche/Driver/CheckMain.lean:300-454 checkMainG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::parse_done_refines, then delete this line
    /// The parse and the index are done: `fold` records, `file` of them the
    /// file's, `synthesised` the prelude's.
    fn parse_done(&self, pers: &PersTier, ar: &EStore, fold: usize, file: usize, synthesised: u64);
    /// con-leche: ConLeche/Driver/Run.lean:49-55 checkStarts
    /// The check phase starts: `m` jobs on `workers` workers.
    fn check_starts(&self, m: usize, workers: usize);
    /// con-leche: ConLeche/Driver/Run.lean:57-83 checkDone
    /// The check phase ended, at the first failure's position or with every
    /// job passed.
    fn check_done(&self, m: usize, failure: &Option<u64>);
    /// con-leche: ConLeche/Driver/Run.lean:33-36 readStarts
    /// An `.olean` run starts: the heartbeat at `pace`, with the roots it reads.
    fn oleans_read_starts(&self, pace: &Pace, roots: &Vec<Name>);
    /// con-leche: ConLeche/Frontend/Olean/Progress.lean:27-28 ReadNotes.new
    /// The `.olean` read begins: its own lines (`read_notes_say`) are on from
    /// here, at `pace`, timed from now.
    fn read_notes_begin(&self, pace: &Pace);
    /// con-leche: ConLeche/Frontend/Olean/Records.lean:111-142 readOleansAt
    /// The `.olean` read is over: its lines are off from here.
    fn read_notes_end(&self);
    /// con-leche: ConLeche/Driver/Graph.lean:240-251 checkGraphG
    /// The graph check's accept line: the graph's modules and import edges.
    fn graph_accepted(&self, c: &Vec<(NIdx, Vec<ImportRec>)>);
    /// con-leche: ConLeche/Driver/CheckMain.lean:243-298 verdictG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::verdict_failure_refines, then delete this line
    /// The failure line: the error, the record at its fold position, the mode.
    fn verdict_failure(&self, pers: &PersTier, ar: &EStore, ds: &Vec<IDeclaration>, e: &CheckError, i: u64, verified: bool);
    /// con-leche: ConLeche/Driver/CompareJson.lean:36-91 compareJsonG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::solution_failure_refines, then delete this line
    /// A compared run's solution failed its check: the failure line, as the
    /// solution's (the file `solution`).
    fn solution_failure(
        &self,
        pers: &PersTier,
        ar: &EStore,
        ds: &Vec<IDeclaration>,
        e: &CheckError,
        i: u64,
        verified: bool,
        solution: &Vec<u32>,
    );
    /// con-leche: ConLeche/Driver/CompareJson.lean:36-91 compareJsonG
    /// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove checker_io::compare_accepted_refines, then delete this line
    /// A compared run's accept: the challenge's `records` and the solution's
    /// `records_s`, and one line per justified record, `ds[k]` for each `k` of
    /// `holes`, labelled as the challenge declares it.
    fn compare_accepted(
        &self,
        pers: &PersTier,
        ar: &EStore,
        ds: &Vec<IDeclaration>,
        holes: &Vec<usize>,
        records: usize,
        solution: &Vec<u32>,
        records_s: usize,
        verified: bool,
    );
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:232-240 foldChunks
/// **The stream's reads over the file operations**: positional reads of the
/// file at `path`, `CHUNK_SIZE` bytes each, each at the offset the last one
/// ended, to the first empty one.  A failed read ends the input the same way
/// and is KEPT here: the driver reports it in place of whatever the parse of
/// the truncated input said, so a read error is exit 3, never a verdict.
pub struct FileChunks<'a, F: CheckerFs> {
    /// the file operations
    pub fs: &'a F,
    /// the file
    pub path: &'a Vec<u32>,
    /// where the next read starts: the bytes handed out so far
    pub off: u64,
    /// the reads that answered so far: a `usize`, so that the chunks they
    /// handed out are a list a `usize` indexes (`Vec<Vec<u8>>`, the form the
    /// staged lemmas' `parse_chunks` is stated over) on every platform
    pub reads: usize,
    /// the first read failure, if any
    pub err: Option<Vec<u32>>,
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:232-240 foldChunks
impl<'a, F: CheckerFs> ChunkSource for FileChunks<'a, F> {
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:232-240 foldChunks
    /// One read of up to `CHUNK_SIZE` bytes at the offset; empty at the end or
    /// on a failure, and empty for good after a failure.
    fn next_chunk(&mut self) -> Vec<u8> {
        match &self.err {
            Some(_) => return Vec::new(),
            None => (),
        }
        match self.fs.read_range(self.path, self.off, CHUNK_SIZE as u64) {
            Ok(b) => {
                self.off = self.off + (b.len() as u64);
                self.reads = self.reads + 1;
                b
            }
            Err(e) => {
                self.err = Some(e);
                Vec::new()
            }
        }
    }
}
