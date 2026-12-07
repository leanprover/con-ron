//! `ConLeche/Frontend/Paths.lean` — one name appended to a directory, and the
//! names that may be (task #205, upstream #649).
//!
//! Every path the reader forms below a search-path directory is that
//! directory with names appended one at a time, a `/` in between
//! ([`join_name`]); never a platform join, which drops the directory at an
//! absolute operand.  Only a safe name ([`safe_name`]) is appended: one that
//! names an entry of the directory it is looked up in.  Characters are code
//! points (`Vec<u32>`), as every `String` of the core.

use crate::kernel::expr;
use crate::frontend::text;

/// con-leche: ConLeche/Frontend/Paths.lean:18-21 nameChar
/// **A character a safe name may hold**: an ASCII letter or digit, `_`, `'`,
/// `!`, or `.`.
pub fn name_char(c: u32) -> bool {
    (97 <= c && c <= 122)
        || (65 <= c && c <= 90)
        || (48 <= c && c <= 57)
        || c == 95
        || c == 39
        || c == 33
        || c == 46
}

/// con-leche: none — `Char.toUpper`: an ASCII lower-case letter to its
/// upper case, every other character unchanged.
pub fn to_upper(c: u32) -> u32 {
    if 97 <= c && c <= 122 { c - 32 } else { c }
}

/// con-leche: ConLeche/Frontend/Paths.lean:23-30 deviceName
/// **A Windows device name** (`CON`, `PRN`, `AUX`, `NUL`, `COM1` to `COM9`,
/// `LPT1` to `LPT9`), in any case, as the part of a name before its first `.`.
/// Deviation: the cited `takeWhile` and `map` are one loop, the first four
/// characters upper-cased in place, the length of the part counted.
pub fn device_name(cs: &Vec<u32>) -> bool {
    let mut n = 0usize;
    while n < cs.len() && cs[n] != 46 {
        n += 1;
    }
    if n == 3 {
        let a = to_upper(cs[0]);
        let b = to_upper(cs[1]);
        let c = to_upper(cs[2]);
        (a == 67 && b == 79 && c == 78)
            || (a == 80 && b == 82 && c == 78)
            || (a == 65 && b == 85 && c == 88)
            || (a == 78 && b == 85 && c == 76)
    } else if n == 4 {
        let a = to_upper(cs[0]);
        let b = to_upper(cs[1]);
        let c = to_upper(cs[2]);
        let d = to_upper(cs[3]);
        ((a == 67 && b == 79 && c == 77) || (a == 76 && b == 80 && c == 84)) && 49 <= d && d <= 57
    } else {
        false
    }
}

/// con-leche: none — `cs.all nameChar`
pub fn all_name_chars(cs: &Vec<u32>) -> bool {
    let mut i = 0usize;
    while i < cs.len() {
        if !name_char(cs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/Paths.lean:32-40 safeName
/// **A safe name**: 1 to 255 characters, each a `name_char`, the first and the
/// last not `.`, and not a Windows device name.
pub fn safe_name(c: &Vec<u32>) -> bool {
    1 <= c.len()
        && c.len() <= 255
        && all_name_chars(c)
        && c[0] != 46
        && c[c.len() - 1] != 46
        && !device_name(c)
}

/// con-leche: ConLeche/Frontend/Paths.lean:42-46 safeComp
/// **A safe component of a module name**: a safe name of at most 200
/// characters, so that each of the module's file names is a safe name too.
pub fn safe_comp(c: &Vec<u32>) -> bool {
    safe_name(c) && c.len() <= 200
}

/// con-leche: ConLeche/Frontend/Paths.lean:48-51 joinName
/// **One name appended to a path**, with a `/` in between, whatever the path
/// is.
pub fn join_name(d: &Vec<u32>, c: &Vec<u32>) -> Vec<u32> {
    let out = text::cat(expr::str_copy(d), &{ const M: [u32; 1] = [47]; crate::kernel::core_types::code_points(&M) });
    text::cat(out, c)
}
