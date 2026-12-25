//! The simple scheduler: `con-ron --olean --schedule` (con-leche's
//! `Driver/Schedule/Run.lean`, its process loop cut down to what a correct run
//! needs).
//!
//! ```text
//! con-ron [OPTIONS] --olean --schedule [--jobs=N] [--schedule-order=ORDER]
//!         [--schedule-timeout=S] [--worker-stack-size=SIZE] --search-path=DIRS [--] MODULE
//! con-ron [OPTIONS] --olean --schedule --compare [--trusted-search-path=DIRS]
//!         --search-path=DIRS [--] CHALLENGE SOLUTION
//! ```
//!
//! After the graph check (`modular::schedule`, in this process), the workers are
//! exactly the `--module` commands `--schedule-commands` prints, each with
//! `--jobs=1`, started as children of this binary (`std::env::current_exe`), at
//! most `--jobs=N` at a time, in the start order; their stdin closed, their stdout
//! read for its accept line alone, their stderr kept.  Each finished worker is one line on stdout; at
//! the end each failing module's verdict and its last stderr line are written to
//! stderr, then upstream's verdict line (`summary`), with upstream's exit-code
//! rule.
//!
//! Of upstream's scheduler this leaves out the memory budget and its kills, the
//! thread budget (every worker runs one thread), the log and its resumption, the
//! status part of the lines and the heartbeat, the cgroup's OOM-kill counter and
//! the signal handling (an interrupt reaches the workers through the terminal's
//! process group).  `--schedule-log` and `--schedule-memory` are usage errors
//! (`modular::schedule`).  Outside the theorems, as upstream's: the guarantee is
//! that of the commands it runs.

use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:141-147 signalName
/// The usual signals' names.
fn signal_name(n: i32) -> Option<&'static str> {
    match n {
        1 => Some("SIGHUP"),
        2 => Some("SIGINT"),
        3 => Some("SIGQUIT"),
        4 => Some("SIGILL"),
        6 => Some("SIGABRT"),
        7 => Some("SIGBUS"),
        8 => Some("SIGFPE"),
        9 => Some("SIGKILL"),
        11 => Some("SIGSEGV"),
        13 => Some("SIGPIPE"),
        15 => Some("SIGTERM"),
        _ => None,
    }
}

/// con-leche: none — **the signal that ended a process**, where the platform has
/// signals (Unix); `None` elsewhere, where every ending has an exit code (on
/// Windows an abnormal ending is an `NTSTATUS` code, so its verdict is `exit N`).
#[cfg(unix)]
fn exit_signal(st: &std::process::ExitStatus) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    st.signal()
}

/// con-leche: none — no signals off Unix: see the Unix twin above.
#[cfg(not(unix))]
fn exit_signal(_st: &std::process::ExitStatus) -> Option<i32> {
    None
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:149-162 exitVerdict
/// **A worker's verdict** from how it ended and its stderr `diag`: `0` to `3` as
/// they are, `exit N` for another code; ended by a signal, `stack` (SIGABRT and
/// a stack overflow's message: Lean's, or Rust's), else `signal N (NAME)`.  No
/// `oom-kill`: the cgroup's counter is not read.
pub fn exit_verdict(st: &std::process::ExitStatus, diag: &str) -> String {
    match (st.code(), exit_signal(st)) {
        (Some(c), _) if (0..=3).contains(&c) => c.to_string(),
        (Some(c), _) => format!("exit {}", c),
        (None, Some(s)) => {
            if s == 6 && (diag.contains("Stack overflow detected") || diag.contains("has overflowed its stack")) {
                "stack".to_string()
            } else {
                match signal_name(s) {
                    Some(n) => format!("signal {} ({})", s, n),
                    None => format!("signal {}", s),
                }
            }
        }
        (None, None) => "exit ?".to_string(),
    }
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:233-236 passedOn
/// The lines of a worker's stderr worth passing on: all but the empty ones and
/// its statistics.
fn passed_on(msg: &str) -> Vec<&str> {
    msg.lines().filter(|l| !l.is_empty() && !l.contains(": stats:")).collect()
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:238-244 stackHint
/// The hint after a `stack` verdict: the stack size the worker ran at.
fn stack_hint(m: &str, stack_kb: Option<u64>) -> String {
    let now = match stack_kb {
        Some(k) => format!("{} KiB", k),
        None => "the inherited one".to_string(),
    };
    format!(
        "con-ron: schedule: {}: the worker overflowed its stack; rerun with a larger \
         --worker-stack-size (now {})",
        m, now
    )
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:197-209 WorkerStats
/// **A finished worker**: its verdict, its stderr, and, in a run that allows
/// axioms, whether its module declares non-standard ones (its accept line's
/// note).
#[derive(Clone)]
pub struct Finished {
    pub verdict: String,
    pub diag: String,
    pub axioms: Option<bool>,
}

/// con-leche: none — a module no worker answered for
impl Finished {
    /// con-leche: none — a module no worker answered for
    pub fn missing() -> Finished {
        Finished { verdict: "missing".to_string(), diag: String::new(), axioms: None }
    }
}

/// con-leche: ConLeche/Driver/Schedule/Worker.lean:211-231 workerStats
/// What a worker's stdout says of the axioms: its accept line's note.
fn axioms_said(out: &str) -> Option<bool> {
    let l = out.lines().find(|l| l.starts_with("con-ron: accepted "))?;
    if l.contains(crate::std_io::AXIOMS_WITH) {
        Some(true)
    } else if l.contains(crate::std_io::AXIOMS_WITHOUT) {
        Some(false)
    } else {
        None
    }
}

/// con-leche: ConLeche/Driver/Schedule/Run.lean:125-135 spawnW
/// **One worker, start to end**: `app` at `args`, `LEAN_STACK_SIZE_KB` set where
/// `stack_kb` is given, stdin closed, stdout and stderr read whole;
/// killed after `timeout_s` seconds where that is not 0 (the verdict `timeout`).
/// What it left, and its run time in ms.
fn run_worker(app: &str, args: &[String], stack_kb: Option<u64>, timeout_s: u64) -> (Finished, u128) {
    let failed = |what: &str, e: std::io::Error| Finished {
        verdict: "3".to_string(),
        diag: format!("con-ron: schedule: the worker could not be {}: {}", what, e),
        axioms: None,
    };
    let t0 = Instant::now();
    let mut cmd = Command::new(app);
    cmd.args(args).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    if let Some(k) = stack_kb {
        cmd.env("LEAN_STACK_SIZE_KB", k.to_string());
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return (failed("started", e), 0),
    };
    let out = child.stdout.take();
    let err = child.stderr.take();
    let out_t = std::thread::spawn(move || read_whole(out));
    let err_t = std::thread::spawn(move || read_whole(err));
    let mut timed_out = false;
    let status = loop {
        if timeout_s == 0 {
            break child.wait();
        }
        match child.try_wait() {
            Ok(Some(st)) => break Ok(st),
            Ok(None) => {
                if timeout_s > 0 && t0.elapsed() > Duration::from_secs(timeout_s) {
                    let _ = child.kill();
                    timed_out = true;
                    break child.wait();
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => break Err(e),
        }
    };
    let axioms = axioms_said(&out_t.join().unwrap_or_default());
    let diag = err_t.join().unwrap_or_default();
    let ms = t0.elapsed().as_millis();
    match status {
        _ if timed_out => (Finished { verdict: "timeout".to_string(), diag, axioms: None }, ms),
        Ok(st) => (Finished { verdict: exit_verdict(&st, &diag), diag, axioms }, ms),
        Err(e) => (failed("waited for", e), ms),
    }
}

/// con-leche: none — a child's stream, read to its end
fn read_whole<R: Read>(r: Option<R>) -> String {
    let mut s = Vec::new();
    if let Some(mut r) = r {
        let _ = r.read_to_end(&mut s);
    }
    String::from_utf8_lossy(&s).into_owned()
}

/// con-leche: ConLeche/Driver/Schedule/Status.lean:178-186 finishText
/// A finished worker's line: the count so far, its run time, `FAILED <verdict>`
/// where it is not 0, the module.
fn finish_text(done: usize, total: usize, ms: u128, w: &str, m: &str) -> String {
    let mark = if w == "0" { String::new() } else { format!("FAILED {}  ", w) };
    format!("[{}/{}]  t={:>7}s  {}{}", done, total, crate::driver::ms_secs(ms), mark, m)
}

/// con-leche: ConLeche/Driver/Schedule/Run.lean:212-590 run
/// **The workers**: `work[i]` is the module `i` of the start order (its
/// spelling for the lines, its worker's arguments), run by `jobs` threads, each
/// taking the next unstarted module.  What each one left, by index.
pub fn run(app: &str, work: &[(String, Vec<String>)], jobs: u64, stack_kb: Option<u64>, timeout_s: u64) -> Vec<Finished> {
    let total = work.len();
    let mut res: Vec<Finished> = vec![Finished::missing(); total];
    let next = AtomicUsize::new(0);
    let (tx, rx) = mpsc::channel::<(usize, Finished, u128)>();
    let n = std::cmp::max(1, std::cmp::min(jobs as usize, total));
    std::thread::scope(|sc| {
        for _ in 0..n {
            let tx = tx.clone();
            let next = &next;
            sc.spawn(move || loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= total {
                    break;
                }
                let (f, ms) = run_worker(app, &work[i].1, stack_kb, timeout_s);
                if tx.send((i, f, ms)).is_err() {
                    break;
                }
            });
        }
        drop(tx);
        let mut done = 0;
        let out = std::io::stdout();
        for (i, f, ms) in rx {
            done += 1;
            let mut o = out.lock();
            let _ = writeln!(o, "{}", finish_text(done, total, ms, &f.verdict, &work[i].0));
            let _ = o.flush();
            res[i] = f;
        }
    });
    res
}

/// con-leche: ConLeche/Driver/Schedule/Run.lean:592-616 summary
/// **The run's verdict**, the modules `mods` in the graph's order with their
/// verdicts and stderr: each failing one's verdict and last stderr line on
/// stderr (the stack hint after a `stack`), then 0 and the accept line where
/// every worker answered 0, with whether a module declares non-standard axioms
/// where the run allows them; else the first failing module in the graph's order
/// named, and its code (`timeout`, `stack`, `signal …`, `exit N`: 3).
pub fn summary(mods: &[(String, Finished)], cfg: &crate::modular::WorkerConfig, stack_kb: Option<u64>) -> u8 {
    let bad: Vec<&(String, Finished)> = mods.iter().filter(|x| x.1.verdict != "0").collect();
    let e = std::io::stderr();
    let mut e = e.lock();
    for (m, f) in &bad {
        let (w, diag) = (&f.verdict, &f.diag);
        match passed_on(diag).last() {
            Some(l) => {
                let _ = writeln!(e, "con-ron: schedule: {}: {}: {}", m, w, l);
            }
            None => {
                let _ = writeln!(e, "con-ron: schedule: {}: {}", m, w);
            }
        }
        if w == "stack" {
            let _ = writeln!(e, "{}", stack_hint(m, stack_kb));
        }
    }
    match bad.first() {
        None => {
            drop(e);
            let mut o = std::io::stdout().lock();
            // a worker that did not say counts as one with axioms
            let found = mods.iter().any(|x| x.1.axioms != Some(false));
            let note = crate::std_io::axiom_note(cfg.allow_axioms, found);
            let _ = writeln!(o, "con-ron: accepted {} modules, one worker each{} ({})", mods.len(), note, cfg.tag);
            let _ = o.flush();
            0
        }
        Some((m, f)) => {
            let w = &f.verdict;
            let _ = writeln!(
                e,
                "con-ron: {} of {} modules not accepted; the first in the graph's order: {} ({}) ({})",
                bad.len(),
                mods.len(),
                m,
                w,
                cfg.tag
            );
            match w.as_str() {
                "1" => 1,
                "2" => 2,
                _ => 3,
            }
        }
    }
}
