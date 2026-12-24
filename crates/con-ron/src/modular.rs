//! The scheduler's part of con-leche's `Driver/Schedule.lean` (`--olean
//! --schedule`, `crate::schedule` the processes), and the copies' report lines
//! of the compare worker (`copy_line`, which `std_io` renders with).
//!
//! ```text
//! con-ron [OPTIONS] --olean --schedule[-OPT=V] --search-path=DIRS [--] MODULE
//! con-ron [OPTIONS] --olean --schedule-commands [--schedule-order=graph]
//!         [--worker-stack-size=SIZE] --search-path=DIRS [--] MODULE
//! ```
//!
//! The scheduler is con-leche's `liftIO`: outside the theorems, run by the
//! instance's `run_schedule` once the verified driver has made the usage
//! checks.  **Its graph** is the verified core's `modular::graph::graph_of` over
//! the files (`olean_fs::StdFs`), the root's closure through the solution's
//! lookup; at a compared run the challenge's closure is then walked through the
//! trusted path alone (`driver::compare_module::chal_walk`, the verified
//! driver's).  **`--schedule-commands`** prints the commands that check the
//! closure, one per line, shell-quoted as upstream's: the graph check of the
//! root, then one `--olean --module` run per module of the closure, in the
//! scheduler's start order.  Nothing is started.  `--schedule` without
//! `-commands` runs those workers (`crate::schedule`).
//!
//! The calls of the verified core are marked `ConRon.MainTheorem.Stages: <premise>`.

use con_ron_core::arena::config::Config;
use con_ron_core::arena::env as ienv;
use con_ron_core::arena::env::IDeclaration;
use con_ron_core::arena::handle::NIdx;
use con_ron_core::arena::monad;
use con_ron_core::arena::monad::AState;
use con_ron_core::arena::pins::intern_reserved_pins;
use con_ron_core::arena::store::PersTier;
use con_ron_core::frontend::compare as fcompare;
use con_ron_core::frontend::modular::graph;
use con_ron_core::frontend::modular::worker;
use con_ron_core::frontend::modular::worker::WorkerRead;
use con_ron_core::frontend::olean::index;
use con_ron_core::frontend::olean::spec;
use con_ron_core::frontend::olean::spec::OleanPins;
use con_ron_core::frontend::pace::Pace;
use con_ron_core::kernel::core_types::CheckError;
use con_ron_core::kernel::name::{self, Name, NameKind};
use con_ron_core::ron::hashmap::Dup;
use con_ron_core::ron::hashmap2::HashMap2;

use crate::driver;
use crate::olean_fs;
use crate::render;

/// con-leche: none — the start of a graph walk: the reserved-name pins, the
/// reader's pins
/// The state a graph walk starts from: the reserved-name pins interned into a
/// fresh store (as every run's first step), the reader's known handles.
fn graph_start(pers: &PersTier, st: &mut AState) -> Result<OleanPins, u8> {
    // ConRon.MainTheorem.Stages: h1
    match intern_reserved_pins(pers, st) {
        Ok(()) => (),
        Err(e) => {
            eprintln!("con-ron: the reserved-name pins do not intern ({})", driver::message(&e));
            return Err(3);
        }
    }
    // ConRon.MainTheorem.Stages: hpk (`olean_pins`)
    match spec::olean_pins(pers, &mut st.store) {
        Ok(pk) => Ok(pk),
        Err(e) => {
            eprintln!("con-ron: graph: {}", driver::error_text(&e));
            Err(driver::exit_code(&e))
        }
    }
}

/// con-leche: ConLeche/Driver/Graph.lean:240-251 checkGraphG
/// A graph walk's failure: its line, and its exit code.
fn graph_failed(e: &CheckError) -> u8 {
    eprintln!("con-ron: graph: {}", driver::error_text(e));
    driver::exit_code(e)
}

// ---------------------------------------------------------------------------
// `--schedule-commands`: the commands that check a closure

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:42-50 spell
/// con-leche: ConLeche/Driver/Schedule/Worker.lean:39-40 spellComp
/// A module's name as the command line spells it, each component in `«»`.  It
/// reads back as the module (`parse_mod_name`) where the module is a
/// `safe_mod_name`, as every module the scheduler checks is.  Deviation: the cited recursion on the name is a loop over its
/// components, root first; the word is the same.
pub fn spell(m: &Name) -> String {
    let mut comps: Vec<String> = Vec::new();
    let mut n = m;
    loop {
        match &n.0.kind {
            NameKind::Anonymous => break,
            NameKind::Str(p, s) => {
                comps.push(s.iter().filter_map(|c| char::from_u32(*c)).collect());
                n = p;
            }
            NameKind::Num(p, k) => {
                comps.push(k.to_string());
                n = p;
            }
        }
    }
    comps.reverse();
    comps.iter().map(|c| format!("«{}»", c)).collect::<Vec<_>>().join(".")
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:52-56 pathArgs
/// **The flags of a lookup**: `--search-path=D`, or with trusted directories
/// `T`, `--trusted-search-path=T --search-path=D` (each colon-separated).
pub fn path_args(trusted: &str, dirs: &str) -> Vec<String> {
    if trusted.is_empty() {
        vec![format!("--search-path={}", dirs)]
    } else {
        vec![format!("--trusted-search-path={}", trusted), format!("--search-path={}", dirs)]
    }
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:58-62 configArgs
/// **The configuration's flags, as the workers get them.**  Upstream's
/// `--no-loop-partial-evaluation` is not among them: a worker is this binary,
/// which has no such evaluation.
pub fn config_args(cfg: &Config) -> Vec<String> {
    let mut v = vec![
        crate::std_io::mode_flag(&cfg.mode).to_string(),
        format!("--max-nat-size={}", con_ron_dump::natdec::to_decimal(&cfg.max_nat_size)),
    ];
    if cfg.allow_axioms {
        v.push("--allow-axioms".to_string());
    }
    v
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:67-73 workerArgs
/// **A worker's arguments** at module `m`: `--olean --module`, `--jobs=T` where
/// `jobs` is `Some(T)`, the configuration's flags (`config_args`), the lookup's
/// flags `paths` (`path_args`), then `--` and `spell m` last.
pub fn worker_args(config: &[String], paths: &[String], jobs: Option<u64>, m: &Name) -> Vec<String> {
    let mut v: Vec<String> = vec!["--olean".to_string(), "--module".to_string()];
    if let Some(t) = jobs {
        v.push(format!("--jobs={}", t));
    }
    v.extend(config.iter().cloned());
    v.extend(paths.iter().cloned());
    v.push("--".to_string());
    v.push(spell(m));
    v
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:75-81 cmpWorkerArgs
/// **The compare worker's arguments** at challenge `c` and solution `s`:
/// `--olean --module --compare`, as `worker_args`, then `--`, `spell c` and
/// `spell s`.
pub fn cmp_worker_args(config: &[String], paths: &[String], jobs: Option<u64>, c: &Name, s: &Name) -> Vec<String> {
    let mut v: Vec<String> = vec!["--olean".to_string(), "--module".to_string(), "--compare".to_string()];
    if let Some(t) = jobs {
        v.push(format!("--jobs={}", t));
    }
    v.extend(config.iter().cloned());
    v.extend(paths.iter().cloned());
    v.push("--".to_string());
    v.push(spell(c));
    v.push(spell(s));
    v
}

/// con-leche: none — the local `args` of ConLeche/Driver/Schedule.lean:100-104
/// **Module `m`'s worker** in a run at `root`: the compare worker
/// (`cmp_worker_args` at `root` and the solution) where a solution `cmp` is
/// given and `m == root`, else the plain one (`worker_args`).  The challenge is
/// found by name equality, never by a rendering: `render::name_str` caps a
/// long name, so two names that agree on the capped prefix render alike.
#[allow(clippy::too_many_arguments)]
pub fn args_at(config: &[String], paths: &[String], jobs: Option<u64>, root: &Name, cmp: &Option<Name>, m: &Name) -> Vec<String> {
    match cmp {
        Some(s) if name::beq(m, root) => cmp_worker_args(config, paths, jobs, root, s),
        _ => worker_args(config, paths, jobs, m),
    }
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:83-89 shellQuote
/// A word as a POSIX shell reads it back: as it is where it is not empty and
/// holds only letters, digits and `_-./=:,+@%`, else in single quotes, a `'` in
/// it as `'\''`.
pub fn shell_quote(s: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_-./=:,+@%".contains(c);
    if !s.is_empty() && s.chars().all(plain) {
        s.to_string()
    } else {
        format!("'{}'", s.split('\'').collect::<Vec<_>>().join("'\\''"))
    }
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:91-103 parseSize
/// A memory size in KiB: a number with a unit, `K`, `M`, `G` or `T` (KiB, MiB,
/// GiB, TiB; the lower-case letters too).  No unit is no size.
pub fn parse_size(v: &str) -> Option<u64> {
    let unit: u64 = match v.chars().last() {
        Some('K' | 'k') => 1,
        Some('M' | 'm') => 1024,
        Some('G' | 'g') => 1024 * 1024,
        Some('T' | 't') => 1024 * 1024 * 1024,
        _ => return None,
    };
    let n = to_nat(&v[..v.len() - 1])?;
    n.checked_mul(unit)
}

/// con-leche: none — Lean core's `String.toNat?`
/// A decimal numeral as Lean's `String.toNat?` reads it (`driver::is_nat`, `_`
/// separators allowed), as a `u64`.
fn to_nat(v: &str) -> Option<u64> {
    if !driver::is_nat(v) {
        return None;
    }
    v.chars().filter(|c| *c != '_').collect::<String>().parse::<u64>().ok()
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:123-139 commandLines
/// **The commands that check a closure**, one line each, shell-quoted: the graph
/// check of `root` (`app --check-graph PATHS -- root`), then one worker per
/// module of `mods`, in the order given (`args` at each), each prefixed with
/// `LEAN_STACK_SIZE_KB=K ` where the workers' stack size `stack_kb` is given.
pub fn command_lines(app: &str, paths: &[String], root: &Name, cmp: &Option<Name>, mods: &[Name], args: &dyn Fn(&Name) -> Vec<String>, stack_kb: Option<u64>) -> Vec<String> {
    let line = |ws: &[String]| ws.iter().map(|w| shell_quote(w)).collect::<Vec<_>>().join(" ");
    let env = match stack_kb {
        Some(k) => format!("LEAN_STACK_SIZE_KB={} ", k),
        None => String::new(),
    };
    let mut first: Vec<String> = vec![app.to_string(), "--check-graph".to_string()];
    if cmp.is_some() {
        first.push("--compare".to_string());
    }
    first.extend(paths.iter().cloned());
    first.push("--".to_string());
    first.push(spell(root));
    if let Some(s) = cmp {
        first.push(spell(s));
    }
    let mut out: Vec<String> = vec![line(&first)];
    for m in mods {
        let mut ws: Vec<String> = vec![app.to_string()];
        ws.extend(args(m));
        out.push(format!("{}{}", env, line(&ws)));
    }
    out
}

/// con-leche: ConLeche/Driver/Schedule/Engine.lean:77-80 fnv1a
/// The 64-bit FNV-1a hash of a string's bytes: fixed across runs and machines.
pub fn fnv1a(s: &str) -> u64 {
    s.bytes().fold(14695981039346656037u64, |h, b| (h ^ b as u64).wrapping_mul(1099511628211))
}

/// con-leche: ConLeche/Driver/Schedule/Engine.lean:82-88 shuffle
/// The modules in a fixed pseudo-random order: by the hash of each one's
/// `key` (the callers pass its spelling), the key itself breaking ties.
pub fn shuffle<T>(ms: Vec<T>, key: impl Fn(&T) -> String) -> Vec<T> {
    let mut v: Vec<(u64, String, T)> = ms.into_iter().map(|m| { let k = key(&m); (fnv1a(&k), k, m) }).collect();
    v.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    v.into_iter().map(|x| x.2).collect()
}

/// con-leche: ConLeche/Driver/Schedule/Run.lean:52-68 Opts
/// **The scheduler's settings**: the start order, `--schedule-commands`, the
/// time limit (seconds, 0 for none), and whether a log or a memory limit was
/// asked for (which the simple scheduler does not run, `schedule`).
pub struct Opts {
    pub shuffled: bool,
    pub commands: bool,
    pub timeout: u64,
    pub log: bool,
    pub memory: bool,
}

/// con-leche: ConLeche/Driver/Schedule/Run.lean:70-95 Opts.parse
/// The settings, from the values of the `--schedule[-OPT=VALUE]` flags (`""` for
/// the bare flag, `-log=FILE`, `-memory=SIZE`, `-timeout=S`,
/// `-order=shuffled|graph`, `-commands`), or upstream's message.
pub fn opts_parse(vs: &[String]) -> Result<Opts, String> {
    let mut o = Opts { shuffled: true, commands: false, timeout: 0, log: false, memory: false };
    for v in vs {
        let num = |pre: &str, ok: bool, what: &str| -> Result<(), String> {
            if ok {
                Ok(())
            } else {
                Err(format!(
                    "--schedule{} takes {}, got \"{}\"",
                    &pre[..pre.len() - 1],
                    what,
                    &v[pre.len()..]
                ))
            }
        };
        if v.is_empty() {
        } else if v.starts_with("-log=") {
            o.log = true;
        } else if let Some(x) = v.strip_prefix("-memory=") {
            num("-memory=", parse_size(x).is_some(), "a size with a unit, K, M, G or T (e.g. 512M, 40G)")?;
            o.memory = true;
        } else if let Some(x) = v.strip_prefix("-timeout=") {
            num("-timeout=", to_nat(x).is_some(), "a number")?;
            o.timeout = to_nat(x).unwrap_or(0);
        } else if v == "-order=shuffled" {
            o.shuffled = true;
        } else if v == "-order=graph" {
            o.shuffled = false;
        } else if let Some(x) = v.strip_prefix("-order=") {
            return Err(format!("--schedule-order takes shuffled or graph, got \"{}\"", x));
        } else if v == "-commands" {
            o.commands = true;
        } else {
            return Err(format!("unknown option --schedule{}", v));
        }
    }
    Ok(o)
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:58-62 configArgs
/// The run's configuration, as the scheduler uses it: what its verdict line
/// names (`config_tag`), the flags its workers get (`config_args`), and whether
/// the run allows axioms.
pub struct WorkerConfig {
    pub tag: String,
    pub args: Vec<String>,
    pub allow_axioms: bool,
}

/// con-leche: ConLeche/Driver/Dispatch.lean:26-59 Req
/// **A `--schedule` request**: the lookup (as the command line gave it), the
/// root, the solution of a compared run, the `--schedule` values, and what the
/// printed workers are run with.
pub struct ScheduleReq<'a> {
    pub trusted: &'a [String],
    pub path: &'a [String],
    pub root: Name,
    pub cmp: Option<Name>,
    pub opts: &'a [String],
    pub config: WorkerConfig,
    pub pace: &'a Pace,
    pub jobs: Option<u64>,
    pub stack_kb: Option<u64>,
    /// `--olean-version`'s value, which every worker is given
    pub olean_version: Option<String>,
}

/// con-leche: ConLeche/Driver/Schedule.lean:56-119 scheduleG
/// con-leche: ConLeche/Driver/Schedule/Run.lean:638-648 printCommands
/// con-leche: ConLeche/Driver/Schedule/Run.lean:618-636 runAll
/// **`--schedule[-OPT=V]`**: the settings read (without `--schedule-commands`,
/// a log or a memory limit is a usage error: the simple scheduler runs neither);
/// the root's closure by the graph check (through the solution's lookup at a
/// compared run, then the challenge's closure through the trusted path alone);
/// every module of it a `safe_mod_name`, so each reads back from its spelling
/// on a worker's command line (con-leche task #649); then with `--schedule-commands` the commands that check it on stdout, the
/// modules in the start order, and without it those commands' workers run,
/// each at `--jobs=1`, at most `--jobs` at a time (`schedule::run`), and the
/// run's verdict (`schedule::summary`).
pub fn schedule(q: &ScheduleReq) -> u8 {
    let beat_ok = !matches!(q.pace, Pace::Percent(_));
    if !beat_ok {
        eprintln!("con-ron: --schedule takes --progress=N (milliseconds) or --progress=Ss, not a percentage");
        return 3;
    }
    let o = match opts_parse(q.opts) {
        Ok(o) => o,
        Err(msg) => {
            eprintln!("con-ron: {}", msg);
            return 3;
        }
    };
    if !o.commands && (o.log || o.memory) {
        let what = if o.log { "--schedule-log" } else { "--schedule-memory" };
        eprintln!("con-ron: {} is not supported by con-ron's --schedule", what);
        eprintln!("Try 'con-ron --help' for more information.");
        return 3;
    }
    let cps_all = |v: &[String]| -> Vec<Vec<u32>> { v.iter().map(|d| render::cps(d)).collect() };
    let (trusted, path) = (cps_all(q.trusted), cps_all(q.path));
    let ov: Option<Vec<u32>> = q.olean_version.as_ref().map(|v| render::cps(v));
    // ConRon.MainTheorem.Stages: `startState`
    let mut st = AState::empty();
    // ConRon.MainTheorem.Stages: `emptyTier`
    let pers: &PersTier = &PersTier::empty();
    let pk = match graph_start(pers, &mut st) {
        Ok(pk) => pk,
        Err(code) => return code,
    };
    let root = match monad::intern_name(pers, &mut st, &q.root) {
        Ok(h) => h,
        Err(e) => return graph_failed(&e),
    };
    let cmp: Option<(NIdx, NIdx)> = match &q.cmp {
        None => None,
        Some(s) => match monad::intern_name(pers, &mut st, s) {
            Ok(h) => Some((root.dup2(), h)),
            Err(e) => return graph_failed(&e),
        },
    };
    // the solution's lookup: the trusted path first, then the search path
    let sr = con_ron_core::driver::compare::sol_roots_of(&trusted, &path, &ov);
    // ConRon.MainTheorem.Stages: hgraph (`graph_of` through the solution's lookup)
    let c = match graph::graph_of(&olean_fs::StdFs, &pk, pers, &mut st.store, &sr, &vec![root.dup2()], &cmp) {
        Ok(c) => c,
        Err(e) => return graph_failed(&e),
    };
    if q.cmp.is_some() {
        // the challenge's closure through the trusted path alone (the verified
        // driver's walk, on a store of its own)
        if let Some(e) = con_ron_core::driver::compare_module::chal_walk(&olean_fs::StdFs, &trusted, &path, &ov, &q.root) {
            return graph_failed(&e);
        }
    }
    let mut mods: Vec<Name> = Vec::with_capacity(c.len());
    for e in &c {
        match ienv::read_name(pers, &st.store, &e.0) {
            Ok(n) => mods.push(n),
            Err(e) => return graph_failed(&e),
        }
    }
    // a worker is told its module on its command line, `spell(m)`, which reads
    // back as `m`: every module of the closure is a `safe_mod_name` (con-leche
    // task #649)
    let dirs = q.path.join(":");
    let tdirs = q.trusted.join(":");
    let paths: Vec<String> = if q.cmp.is_some() {
        vec![format!("--trusted-search-path={}", tdirs), format!("--search-path={}", dirs)]
    } else {
        path_args("", &dirs)
    };
    // every worker reads the files as the run does
    let paths: Vec<String> = match &q.olean_version {
        Some(v) => {
            let mut p = paths;
            p.push(format!("--olean-version={}", v));
            p
        }
        None => paths,
    };
    // the printed commands carry `--jobs` only where it is given; the run's
    // workers one thread each
    let wjobs = if o.commands { q.jobs } else { Some(1) };
    let args = |m: &Name| -> Vec<String> { args_at(&q.config.args, &paths, wjobs, &q.root, &q.cmp, m) };
    let app = match std::env::current_exe() {
        Ok(p) => p.to_string_lossy().into_owned(),
        Err(e) => {
            eprintln!("con-ron: cannot find the binary's own path: {}", e);
            return 3;
        }
    };
    if !o.commands {
        // each module carries its place in the graph's order through the
        // shuffle, and its verdict goes back to that place: no rendering or
        // spelling is a key (a rendering is capped, a spelling not injective)
        let graph_order: Vec<String> = mods.iter().map(render::name_str).collect();
        let indexed: Vec<(usize, Name)> = mods.into_iter().enumerate().collect();
        let order = if o.shuffled { shuffle(indexed, |x| spell(&x.1)) } else { indexed };
        let work: Vec<(String, Vec<String>)> = order.iter().map(|(_, m)| (render::name_str(m), args(m))).collect();
        let jobs = q.jobs.unwrap_or_else(driver::default_jobs);
        let res = crate::schedule::run(&app, &work, jobs, q.stack_kb, o.timeout);
        let mut by_place: Vec<Option<crate::schedule::Finished>> = vec![None; graph_order.len()];
        for ((i, _), r) in order.iter().zip(res) {
            by_place[*i] = Some(r);
        }
        let verdicts: Vec<(String, crate::schedule::Finished)> = graph_order
            .into_iter()
            .zip(by_place)
            .map(|(m, r)| (m, r.unwrap_or_else(crate::schedule::Finished::missing)))
            .collect();
        return crate::schedule::summary(&verdicts, &q.config, q.stack_kb);
    }
    let order = if o.shuffled { shuffle(mods, spell) } else { mods };
    for l in command_lines(&app, &paths, &q.root, &q.cmp, &order, &args, q.stack_kb) {
        println!("{}", l);
    }
    0
}

// ---------------------------------------------------------------------------
// `--module` and `--modular`: the worker

/// con-leche: ConLeche/Driver/Worker.lean:365-375 tagKind
/// A stored constant's kind, by its tag (`CKindF.tag`), for the messages.
pub fn tag_kind(t: u64) -> &'static str {
    match t {
        0 => "axiom",
        1 => "definition",
        2 => "theorem",
        3 => "opaque constant",
        4 => "quotient constant",
        5 => "inductive type",
        6 => "constructor",
        7 => "recursor",
        _ => "constant",
    }
}

/// con-leche: none — a code-point message as a Rust `String`
fn text(s: &[u32]) -> String {
    s.iter().filter_map(|c| char::from_u32(*c)).collect()
}

/// con-leche: ConLeche/Driver/Worker.lean:377-388 copyLine
/// **A copy, for the report** (`--compare`'s worker): a hole and the kind of what
/// justifies it, or a constant the challenge restates, with the module it is read
/// from.
pub fn copy_line(pers: &PersTier, st: &mut AState, w: &WorkerRead, owner: &HashMap2<NIdx, u64>, d: &IDeclaration) -> Result<String, CheckError> {
    let n = match fcompare::rec_key(d) {
        Some(n) => n,
        None => return Ok(String::new()),
    };
    let nt = driver::name_of(pers, &st.store, &n);
    let h = match owner.get(&n) {
        Some(k) => match w.reach.homes.get(*k as usize) {
            Some(h) => driver::name_of(pers, &st.store, h),
            None => "[anonymous]".to_string(),
        },
        None => "[anonymous]".to_string(),
    };
    let tag = match w.reads.index.first.get(&n) {
        Some(c) => match index::name_index_at(&w.reads.index, c) {
            Some(p) => p.tag,
            None => 8,
        },
        None => 8,
    };
    let kind = tag_kind(tag);
    let rk = text(&fcompare::rec_kind(d));
    let uses = worker::own_uses_of(&w.home.constants);
    if worker::is_hole_rec(&uses, pers, st, d)? {
        let label = match d {
            IDeclaration::AxiomDecl(_) => "axiom".to_string(),
            _ => format!("{} := sorry", rk),
        };
        Ok(format!("hole {} ({}) justified by {}'s {}", nt, label, h, kind))
    } else {
        Ok(format!("{} {}: {}'s {}", rk, nt, h, kind))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use con_ron_core::frontend::olean::files::parse_mod_name;
    use con_ron_core::frontend::olean::header::safe_mod_name;

    #[test]
    fn quoting() {
        assert_eq!(shell_quote("--search-path=/a/b:c"), "--search-path=/a/b:c");
        assert_eq!(shell_quote(""), "''");
        assert_eq!(shell_quote("«A».«B»"), "'«A».«B»'");
        assert_eq!(shell_quote("it's"), "'it'\\''s'");
    }

    /// Issue #3: a challenge and a solution whose names render alike (both
    /// past the rendering's cap, equal on it) still get different workers.
    #[test]
    fn the_compare_worker_by_name_not_rendering() {
        let long = |last: &str| {
            let s = format!("{}.{}.{}{}", "A".repeat(180), "B".repeat(180), "C".repeat(160), last);
            parse_mod_name(&render::cps(&s)).unwrap()
        };
        let (c, s) = (long("_1"), long("_2"));
        assert_eq!(render::name_str(&c), render::name_str(&s));
        let paths: Vec<String> = vec!["--search-path=.".to_string()];
        let conf = config_args(&con_ron_core::arena::config::config_default());
        let at = |m: &Name| args_at(&conf, &paths, None, &c, &Some(name::dup(&s)), m);
        assert_eq!(at(&c), cmp_worker_args(&conf, &paths, None, &c, &s));
        assert_eq!(at(&s), worker_args(&conf, &paths, None, &s));
    }

    /// con-leche issue #28 and task #649: a safe module's spelling reads back as
    /// the module (`parseModName_spell` upstream); `A».«B`, a number component
    /// and an empty one are not safe module names, and none reads back
    /// (`A».«B`'s spelling is `A.B`'s).
    #[test]
    fn a_safe_module_reads_back() {
        let s = |p: Name, x: &str| name::mk_str(p, render::cps(x));
        let rt = |m: &Name| parse_mod_name(&render::cps(&spell(m)));
        for m in [s(name::anonymous(), "Init"), s(s(name::anonymous(), "A"), "B"), s(s(name::anonymous(), "x.y"), "z'!_1")] {
            assert!(safe_mod_name(&m), "{}", spell(&m));
            assert!(name::beq(&rt(&m).unwrap(), &m), "{}", spell(&m));
        }
        for m in [s(name::anonymous(), "A».«B"), name::mk_num(s(name::anonymous(), "A"), 5), s(s(name::anonymous(), "A"), ""), name::anonymous()] {
            assert!(!safe_mod_name(&m));
            assert!(rt(&m).map_or(true, |r| !name::beq(&r, &m)), "{}", spell(&m));
        }
    }

    /// The shuffle carries a payload: each module keeps its place in the graph.
    #[test]
    fn the_shuffle_keeps_each_place() {
        let ms: Vec<Name> = ["A", "B.C", "D"].iter().map(|x| parse_mod_name(&render::cps(x)).unwrap()).collect();
        let plain: Vec<String> = shuffle(ms.iter().map(name::dup).collect(), spell).iter().map(spell).collect();
        let indexed = shuffle(ms.iter().map(name::dup).enumerate().collect::<Vec<_>>(), |x| spell(&x.1));
        assert_eq!(indexed.iter().map(|x| spell(&x.1)).collect::<Vec<_>>(), plain);
        for (i, m) in &indexed {
            assert!(name::beq(m, &ms[*i]));
        }
    }

    #[test]
    fn spelling() {
        let n = parse_mod_name(&render::cps("Init.Data.«Nat»")).unwrap();
        assert_eq!(spell(&n), "«Init».«Data».«Nat»");
    }

    #[test]
    fn sizes_and_opts() {
        assert_eq!(parse_size("8G"), Some(8 * 1024 * 1024));
        assert_eq!(parse_size("6000"), None);
        assert!(opts_parse(&["-frobnicate".to_string()]).is_err());
        assert!(opts_parse(&["-commands".to_string(), "-order=graph".to_string()]).map(|o| o.commands && !o.shuffled).unwrap());
        assert_eq!(fnv1a(""), 14695981039346656037);
    }
}
