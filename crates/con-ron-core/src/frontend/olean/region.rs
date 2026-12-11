//! `ConLeche/Frontend/Olean/Region.lean` — the byte region (task #142).
//!
//! An `.olean` file is a compacted region: the runtime's object graph with
//! every pointer an absolute address.  **Nothing in the files is trusted**:
//! the files are read into memory, laid end to end, and every object the
//! reader visits is located, bounds-checked and read field by field.
//!
//! ## Deviations
//!
//! * **`Nat` is `u64`** for a location and for what is compared with one.  A
//!   location lies inside a region, which is at most three files of less than
//!   2^60 bytes (`part_of_bytes`), so that `g + 8 + 8 * i` never overflows.  A
//!   length read off the file can be anything: those sums go through
//!   [`sat_add`] and [`sat_mul8`], which stop at `u64::MAX`, above every size,
//!   so that a comparison with a size answers as `Nat`'s does.
//! * **`Region` does not hold its bytes**: every reader takes `bs: &[u8]` beside
//!   `r: &Region`, so that `Region.single` is no copy of the file.  A record with
//!   a borrowed field made Aeneas run out of memory on the smallest loop over it,
//!   40 GB on `region_loc_go`.  `Region.ofParts` has to concatenate, so it returns
//!   the bytes with the record, a [`RegionBuf`].
//! * **A `Nat` field saturates** (`region_nat_sat`): a number that does not fit
//!   a `u64` (only a crafted file holds one) comes back as `u64::MAX`, and the
//!   callers turn that into the `Native` decline (`spec::skel_fits`,
//!   `spec::nat_word`), at the place where the Lean's `Nat` goes on to be used.
//! * **A string is a `Vec<u32>`** of code points (§3.3); `scan_scanner::utf8_decode`
//!   is `String.fromUTF8?`.
//! * `Region.down_lt`, a theorem, is not ported (§3.1).

use crate::frontend::scan_scanner;
use crate::frontend::text;
use crate::kernel::core_types;
use crate::kernel::core_types::CheckError;
use crate::kernel::name;
use crate::ron::nat;
use crate::ron::nat::Nat;

/// con-leche: none — `Nat`'s `+` on a sum one of whose terms was read off a
/// file: it stops at `u64::MAX`, above every size it is compared with (module
/// note).
#[inline(always)]
pub fn sat_add(a: u64, b: u64) -> u64 {
    if a > u64::MAX - b {
        u64::MAX
    } else {
        a + b
    }
}

/// con-leche: none — `Nat`'s `8 * n`, as [`sat_add`].
#[inline(always)]
pub fn sat_mul8(n: u64) -> u64 {
    if n > u64::MAX / 8 {
        u64::MAX
    } else {
        8 * n
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:80-81 rdU8
/// A byte; past the end, `0`.
#[inline(always)]
pub fn rd_u8(b: &[u8], i: u64) -> u8 {
    if i < (b.len() as u64) {
        b[i as usize]
    } else {
        0
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:83-85 rdU32
/// Four bytes, little-endian.
#[inline(always)]
pub fn rd_u32(b: &[u8], i: u64) -> u32 {
    (rd_u8(b, i) as u32)
        | ((rd_u8(b, i + 1) as u32) << 8)
        | ((rd_u8(b, i + 2) as u32) << 16)
        | ((rd_u8(b, i + 3) as u32) << 24)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:87-94 rdU64
/// One bounds check for the eight bytes.  The test is `i ≤ size - 8`, not
/// `i + 8 ≤ size`, so that it needs no sum.
#[inline(always)]
pub fn rd_u64(b: &[u8], i: u64) -> u64 {
    let n = b.len() as u64;
    if 8 <= n && i <= n - 8 {
        let k = i as usize;
        (b[k] as u64)
            | ((b[k + 1] as u64) << 8)
            | ((b[k + 2] as u64) << 16)
            | ((b[k + 3] as u64) << 24)
            | ((b[k + 4] as u64) << 32)
            | ((b[k + 5] as u64) << 40)
            | ((b[k + 6] as u64) << 48)
            | ((b[k + 7] as u64) << 56)
    } else {
        0
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:110-113 headerVersion
/// **The Lean version string of a header**: bytes `7..40` up to the first NUL;
/// the empty string where they are not UTF-8.
pub fn header_version(b: &[u8]) -> Vec<u32> {
    let n = b.len() as u64;
    let hi = if n < 40 { n } else { 40 };
    let mut e = 7u64;
    while e < hi && b[e as usize] != 0 {
        e += 1;
    }
    if e <= 7 {
        return Vec::new();
    }
    match scan_scanner::utf8_decode(b, 7, e as usize) {
        Some(s) => s,
        None => Vec::new(),
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:115-117 decNat?
/// A nonempty string of decimal digits, read: `s[from..to]`.  Deviation: the
/// value saturates at `u64::MAX` (it is only compared with small numbers, below
/// which saturation keeps every answer).
pub fn dec_nat(s: &Vec<u32>, from: usize, to: usize) -> Option<u64> {
    if from >= to {
        return None;
    }
    let mut acc = 0u64;
    let mut i = from;
    while i < to {
        let c = s[i];
        if c < 48 || c > 57 {
            return None;
        }
        let d = (c - 48) as u64;
        acc = if acc > (u64::MAX - d) / 10 { u64::MAX } else { acc * 10 + d };
        i += 1;
    }
    Some(acc)
}

/// con-leche: none — the index of the next `c` in `s[from..to]`, else `to`
/// (`String.splitOn`'s walk over a one-character separator).
pub fn next_sep(s: &Vec<u32>, from: usize, to: usize, c: u32) -> usize {
    let mut i = from;
    while i < to && s[i] != c {
        i += 1;
    }
    i
}

/// con-leche: none — how many `c` are in `s[from..to]` (the parts of
/// `String.splitOn` are one more)
pub fn count_sep(s: &Vec<u32>, from: usize, to: usize, c: u32) -> usize {
    let mut k = 0usize;
    let mut i = from;
    while i < to {
        if s[i] == c {
            k += 1;
        }
        i += 1;
    }
    k
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:119-123 versionTriple?
/// `major.minor.patch`, each a decimal number: `s[from..to]`.
pub fn version_triple(s: &Vec<u32>, from: usize, to: usize) -> Option<(u64, u64, u64)> {
    if count_sep(s, from, to, 46) != 2 {
        return None;
    }
    let d1 = next_sep(s, from, to, 46);
    let d2 = next_sep(s, d1 + 1, to, 46);
    match dec_nat(s, from, d1) {
        None => None,
        Some(a) => match dec_nat(s, d1 + 1, d2) {
            None => None,
            Some(b) => match dec_nat(s, d2 + 1, to) {
                None => None,
                Some(c) => Some((a, b, c)),
            },
        },
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:125-129 versionBelow
/// A version triple below `major.minor.0`: `s[from..to]`.
pub fn version_below(s: &Vec<u32>, from: usize, to: usize, major: u64, minor: u64) -> bool {
    match version_triple(s, from, to) {
        Some((a, b, _)) => a < major || (a == major && b < minor),
        None => false,
    }
}

/// con-leche: none — `String`'s `<`: lexicographic, code point by code point
pub fn str_lt(a: &Vec<u32>, b: &Vec<u32>) -> bool {
    let mut i = 0usize;
    loop {
        if i >= b.len() {
            return false;
        }
        if i >= a.len() {
            return true;
        }
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:131-136 dateBefore
/// `YYYY-MM-DD` before the date `limit` (`YYYYMMDD`), every part a decimal
/// number of its width: the parts `s[y0..y1]`, `s[m0..m1]`, `s[d0..d1]`.  The
/// comparison is `String`'s, code point by code point, of eight digits each.
pub fn date_before(s: &Vec<u32>, y0: usize, y1: usize, m0: usize, m1: usize, d0: usize, d1: usize, limit: &Vec<u32>) -> bool {
    if !(y1 - y0 == 4 && m1 - m0 == 2 && d1 - d0 == 2) {
        return false;
    }
    if dec_nat(s, y0, y1).is_none() || dec_nat(s, m0, m1).is_none() || dec_nat(s, d0, d1).is_none() {
        return false;
    }
    let mut v: Vec<u32> = Vec::with_capacity(8);
    let mut i = y0;
    while i < y1 {
        v.push(s[i]);
        i += 1;
    }
    i = m0;
    while i < m1 {
        v.push(s[i]);
        i += 1;
    }
    i = d0;
    while i < d1 {
        v.push(s[i]);
        i += 1;
    }
    str_lt(&v, limit)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:138-148 builtBefore
/// **A Lean version built before a change**: a release (`4.37.1`) or a release
/// candidate (`4.37.0-rc1`) below `major.minor.0`, or a nightly
/// (`4.38.0-nightly-2026-12-02`) dated before `date` (`YYYYMMDD`).  Any other
/// string is not: unknown means latest.  The parts of `v.splitOn "-"` are read
/// off the separators' positions.
pub fn built_before(v: &Vec<u32>, major: u64, minor: u64, date: &Vec<u32>) -> bool {
    let n = v.len();
    let k = count_sep(v, 0, n, 45);
    let s1 = next_sep(v, 0, n, 45);
    if k == 0 {
        version_below(v, 0, n, major, minor)
    } else if k == 1 {
        // `[x, rc]`: `rc` starts with `rc` and the rest is a decimal number
        s1 + 3 <= n
            && v[s1 + 1] == 114
            && v[s1 + 2] == 99
            && dec_nat(v, s1 + 3, n).is_some()
            && version_below(v, 0, s1, major, minor)
    } else if k == 4 {
        // `[x, "nightly", y, m, d]`
        let s2 = next_sep(v, s1 + 1, n, 45);
        let s3 = next_sep(v, s2 + 1, n, 45);
        let s4 = next_sep(v, s3 + 1, n, 45);
        let w: [u32; 7] = [110, 105, 103, 104, 116, 108, 121];
        let mut nightly = s2 - (s1 + 1) == 7;
        let mut i = 0usize;
        while nightly && i < 7 {
            if v[s1 + 1 + i] != w[i] {
                nightly = false;
            }
            i += 1;
        }
        nightly && version_triple(v, 0, s1).is_some() && date_before(v, s2 + 1, s3, s3 + 1, s4, s4 + 1, n, date)
    } else {
        false
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:150-152 oldIndLayoutV4
/// **A format-4 header of Lean's old `InductiveVal` layout**: built before
/// lean4 #16595 (releases and release candidates below 4.38.0, nightlies before
/// 2026-12-03).
pub fn old_ind_layout_v4(v: &Vec<u32>) -> bool {
    built_before(v, 4, 38, &{ const M: [u32; 8] = [50, 48, 50, 54, 49, 50, 48, 51]; crate::kernel::core_types::code_points(&M) })
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:154-160 formatOfVersion
/// **The `.olean` format version a Lean version writes** (con-leche tasks #659,
/// #665): 2 before lean4 #16214 (releases and release candidates below 4.37.0,
/// nightlies before 2026-11-18), 4 before lean4 #16240 (below 4.38.0, nightlies
/// before 2026-12-09), 5 otherwise.
pub fn format_of_version(v: &Vec<u32>) -> u8 {
    if built_before(v, 4, 37, &{ const M: [u32; 8] = [50, 48, 50, 54, 49, 49, 49, 56]; crate::kernel::core_types::code_points(&M) }) {
        2
    } else if built_before(v, 4, 38, &{ const M: [u32; 8] = [50, 48, 50, 54, 49, 50, 48, 57]; crate::kernel::core_types::code_points(&M) }) {
        4
    } else {
        5
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:162-169 versionString?
/// **A Lean version string as a header names it** (`--olean-version`'s values):
/// `MAJOR.MINOR.PATCH`, optionally followed by `-` and a suffix of printable
/// ASCII without spaces, 32 bytes at most.  Every character is ASCII once the
/// second test holds, so the length in code points is the UTF-8 size.
pub fn version_string(v: &Vec<u32>) -> bool {
    let n = v.len();
    if n > 32 || !all_printable(v) {
        return false;
    }
    let s1 = next_sep(v, 0, n, 45);
    version_triple(v, 0, s1).is_some() && tail_parts_nonempty(v, s1)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:162-169 versionString?
/// `v.all (fun c => 32 < c.val ∧ c.val < 127)`: printable ASCII, no space.
pub fn all_printable(v: &Vec<u32>) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while ok && i < v.len() {
        ok = 32 < v[i] && v[i] < 127;
        i += 1;
    }
    ok
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:162-169 versionString?
/// `parts.tail.all (fun p => !p.isEmpty)` of `v.splitOn "-"`, the first `-` at
/// `j` (or none, `j = v.len()`): no `-` at the end, none twice in a row.
pub fn tail_parts_nonempty(v: &Vec<u32>, j: usize) -> bool {
    let n = v.len();
    let mut ok = true;
    let mut j = j;
    while ok && j < n {
        if j + 1 >= n || v[j + 1] == 45 {
            ok = false;
        } else {
            j = next_sep(v, j + 1, n, 45);
        }
    }
    ok
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:171-175 flagsLayout
/// **Whether a file's `InductiveVal`s carry the five feature flags**, from its
/// format version and its header's Lean version string: always in format 5.
pub fn flags_layout(ver: u8, v: &Vec<u32>) -> bool {
    ver == 5 || (ver == 4 && !old_ind_layout_v4(v))
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:179-185 Part
/// One file of a module: its bytes, the address its byte `0` stands for, and
/// whether its `InductiveVal`s carry the feature flags (`flags_layout`).
pub struct Part {
    pub base: u64,
    pub bytes: Vec<u8>,
    pub flags: bool,
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:187-188 headerSize
pub const HEADER_SIZE: u64 = 88;

/// con-leche: ConLeche/Frontend/Olean/Region.lean:190-192 framed
/// **A framed format version**: 4 and 5 frame the data (its size after the
/// header, the closure tables after it); 2 does not.
#[inline(always)]
pub fn framed(ver: u8) -> bool {
    ver == 4 || ver == 5
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:194-199 rootSlot
/// **The root slot** of a file: right after the header in version 2, after the
/// header and the data's size in versions 4 and 5.  A function of the version
/// byte.
pub fn root_slot(b: &[u8]) -> u64 {
    if framed(rd_u8(b, 5)) {
        HEADER_SIZE + 8
    } else {
        HEADER_SIZE
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:201-202 dataStart
/// The byte offset of the first object: the root slot, then the objects.
pub fn data_start(b: &[u8]) -> u64 {
    root_slot(b) + 8
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:204-209 dataEnd
/// **The end of a file's objects**: in versions 4 and 5 the data's size past
/// its start, in version 2 the end of the file; never past the bytes given.
pub fn data_end(b: &[u8]) -> u64 {
    let n = b.len() as u64;
    if framed(rd_u8(b, 5)) {
        let e = sat_add(HEADER_SIZE + 8, rd_u64(b, HEADER_SIZE));
        if n < e {
            n
        } else {
            e
        }
    } else {
        n
    }
}

/// con-leche: none — the port's cap on a file's size, the reason a location
/// fits its word (module note).  2^60 bytes is an exbibyte.
pub const PART_MAX: u64 = 1 << 60;

/// con-leche: ConLeche/Frontend/Olean/Region.lean:211-244 headerOk
/// **The checks of a file's header**, those that hold of every prefix of it
/// holding the header and its first word, and **the one check of a header
/// against `--olean-version`** (`ov`, con-leche tasks #659, #660): the version
/// given must write the file's format version (`format_of_version`).  The path
/// is rendered (`display_path`, task #131).
pub fn header_ok(ov: &Option<Vec<u32>>, path: &Vec<u32>, b: &[u8]) -> Result<(), CheckError> {
    let size = b.len() as u64;
    if size < HEADER_SIZE + 8 {
        let m = path_msg(path, { const M: [u32; 13] = [58, 32, 116, 114, 117, 110, 99, 97, 116, 101, 100, 58, 32]; crate::kernel::core_types::code_points(&M) });
        let m = text::cat(m, &text::u64_str(size));
        let m = text::cat(m, &{ const M: [u32; 48] = [32, 98, 121, 116, 101, 115, 44, 32, 97, 110, 32, 46, 111, 108, 101, 97, 110, 32, 104, 101, 97, 100, 101, 114, 32, 97, 110, 100, 32, 105, 116, 115, 32, 102, 105, 114, 115, 116, 32, 119, 111, 114, 100, 32, 97, 114, 101, 32]; crate::kernel::core_types::code_points(&M) });
        return Err(core_types::internal(text::cat(m, &text::u64_str(HEADER_SIZE + 8))));
    }
    if !(b[0] == 111 && b[1] == 108 && b[2] == 101 && b[3] == 97 && b[4] == 110) {
        let shown: Vec<u32> = match scan_scanner::utf8_decode(b, 0, 5) {
            Some(s) => s,
            None => { const M: [u32; 1] = [63]; crate::kernel::core_types::code_points(&M) },
        };
        let m = path_msg(path, { const M: [u32; 42] = [58, 32, 110, 111, 116, 32, 97, 110, 32, 46, 111, 108, 101, 97, 110, 32, 102, 105, 108, 101, 58, 32, 116, 104, 101, 32, 102, 105, 114, 115, 116, 32, 98, 121, 116, 101, 115, 32, 97, 114, 101, 32]; crate::kernel::core_types::code_points(&M) });
        let m = text::cat(m, &name::display_str(&shown));
        return Err(core_types::internal(text::cat(m, &{ const M: [u32; 18] = [44, 32, 101, 120, 112, 101, 99, 116, 101, 100, 32, 96, 111, 108, 101, 97, 110, 96]; crate::kernel::core_types::code_points(&M) })));
    }
    let ver = rd_u8(b, 5);
    let known = ver == 2 || framed(ver);
    if !known {
        let m = path_msg(path, { const M: [u32; 24] = [58, 32, 46, 111, 108, 101, 97, 110, 32, 102, 111, 114, 109, 97, 116, 32, 118, 101, 114, 115, 105, 111, 110, 32]; crate::kernel::core_types::code_points(&M) });
        let m = text::cat(m, &text::u64_str(ver as u64));
        return Err(core_types::not_implemented(text::cat(m, &{ const M: [u32; 40] = [32, 40, 116, 104, 105, 115, 32, 114, 101, 97, 100, 101, 114, 32, 114, 101, 97, 100, 115, 32, 118, 101, 114, 115, 105, 111, 110, 115, 32, 50, 44, 32, 52, 32, 97, 110, 100, 32, 53, 41]; crate::kernel::core_types::code_points(&M) })));
    }
    match ov {
        Some(v) => {
            let f = format_of_version(v);
            if ver != f {
                let m = path_msg(path, { const M: [u32; 24] = [58, 32, 46, 111, 108, 101, 97, 110, 32, 102, 111, 114, 109, 97, 116, 32, 118, 101, 114, 115, 105, 111, 110, 32]; crate::kernel::core_types::code_points(&M) });
                let m = text::cat(m, &text::u64_str(ver as u64));
                let m = text::cat(m, &{ const M: [u32; 22] = [44, 32, 98, 117, 116, 32, 45, 45, 111, 108, 101, 97, 110, 45, 118, 101, 114, 115, 105, 111, 110, 61]; crate::kernel::core_types::code_points(&M) });
                let m = text::cat(m, v);
                let m = text::cat(m, &{ const M: [u32; 23] = [32, 119, 114, 105, 116, 101, 115, 32, 102, 111, 114, 109, 97, 116, 32, 118, 101, 114, 115, 105, 111, 110, 32]; crate::kernel::core_types::code_points(&M) });
                return Err(core_types::internal(text::cat(m, &text::u64_str(f as u64))));
            }
        }
        None => {}
    }
    let gmp = gmp_ok(ver, b);
    if !gmp {
        return Err(core_types::not_implemented(path_msg(path, { const M: [u32; 29] = [58, 32, 46, 111, 108, 101, 97, 110, 32, 119, 105, 116, 104, 32, 110, 111, 110, 45, 71, 77, 80, 32, 98, 105, 103, 110, 117, 109, 115]; crate::kernel::core_types::code_points(&M) })));
    }
    if size % 8 != 0 {
        return Err(core_types::internal(path_msg(path, { const M: [u32; 29] = [58, 32, 110, 111, 116, 32, 97, 32, 119, 104, 111, 108, 101, 32, 110, 117, 109, 98, 101, 114, 32, 111, 102, 32, 119, 111, 114, 100, 115]; crate::kernel::core_types::code_points(&M) })));
    }
    let base = rd_u64(b, 80);
    if !(base % 8 == 0 && base <= u64::MAX - size) {
        return Err(core_types::internal(path_msg(path, { const M: [u32; 18] = [58, 32, 98, 97, 100, 32, 98, 97, 115, 101, 32, 97, 100, 100, 114, 101, 115, 115]; crate::kernel::core_types::code_points(&M) })));
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:211-244 headerOk
/// `headerOk`'s test of the bignum flag, `ver == 5 || rdU8 b 6 &&& 1 == 1`: format 5
/// has no flag, before it bit 0 says GMP bignums.  A function of its own so that
/// the extraction types it as `Bool`.
pub fn gmp_ok(ver: u8, b: &[u8]) -> bool {
    ver == 5 || rd_u8(b, 6) & 1 == 1
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:246-262 Part.ofBytes
/// **A whole file, validated**, its `InductiveVal` layout decided by
/// `flags_layout` from the format version and the header's Lean version
/// string, or `ov` in its place: its header (`header_ok`), and in versions 4
/// and 5 the extent of its data, which must leave exactly the eight zero bytes of
/// empty closure tables at the end of the file.  Deviation: a file past
/// [`PART_MAX`] is the `Native` decline before anything else is looked at.
pub fn part_of_bytes(ov: &Option<Vec<u32>>, path: &Vec<u32>, b: Vec<u8>) -> Result<Part, CheckError> {
    let size = b.len() as u64;
    if PART_MAX <= size {
        return Err(core_types::native(path_msg(path, { const M: [u32; 43] = [58, 32, 97, 110, 32, 46, 111, 108, 101, 97, 110, 32, 102, 105, 108, 101, 32, 112, 97, 115, 116, 32, 116, 104, 101, 32, 112, 111, 114, 116, 39, 115, 32, 115, 105, 122, 101, 32, 108, 105, 109, 105, 116]; crate::kernel::core_types::code_points(&M) })));
    }
    match header_ok(ov, path, &b) {
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    let ver = rd_u8(&b, 5);
    if framed(ver) {
        if data_end(&b) + 8 != size {
            let m = path_msg(path, { const M: [u32; 18] = [58, 32, 116, 104, 101, 32, 100, 97, 116, 97, 39, 115, 32, 115, 105, 122, 101, 32]; crate::kernel::core_types::code_points(&M) });
            let m = text::cat(m, &text::u64_str(rd_u64(&b, HEADER_SIZE)));
            let m = text::cat(m, &{ const M: [u32; 27] = [32, 100, 111, 101, 115, 32, 110, 111, 116, 32, 109, 97, 116, 99, 104, 32, 116, 104, 101, 32, 102, 105, 108, 101, 39, 115, 32]; crate::kernel::core_types::code_points(&M) });
            let m = text::cat(m, &text::u64_str(size));
            return Err(core_types::internal(text::cat(m, &{ const M: [u32; 6] = [32, 98, 121, 116, 101, 115]; crate::kernel::core_types::code_points(&M) })));
        }
        if rd_u64(&b, size - 8) != 0 {
            return Err(core_types::internal(path_msg(path, { const M: [u32; 60] = [58, 32, 99, 108, 111, 115, 117, 114, 101, 32, 116, 97, 98, 108, 101, 115, 32, 97, 102, 116, 101, 114, 32, 116, 104, 101, 32, 100, 97, 116, 97, 32, 40, 97, 110, 32, 46, 111, 108, 101, 97, 110, 32, 104, 111, 108, 100, 115, 32, 110, 111, 32, 99, 108, 111, 115, 117, 114, 101, 41]; crate::kernel::core_types::code_points(&M) })));
        }
    }
    let flags = match ov {
        Some(v) => flags_layout(ver, v),
        None => flags_layout(ver, &header_version(&b)),
    };
    Ok(Part { base: rd_u64(&b, 80), bytes: b, flags })
}

/// con-leche: none — the `{path}: …` of `Part.ofBytes`'s messages
/// A path and the rest of a message.
pub fn path_msg(path: &Vec<u32>, rest: Vec<u32>) -> Vec<u32> {
    text::cat(display_path(path), &rest)
}

/// con-leche: none — con-leche prints a path raw
/// A path, for a message: as it is when it holds nothing a display must escape,
/// else `display_str` of it.  The driver's `render::display_path` in the core,
/// for the messages the reader makes (task #131's deviation).
pub fn display_path(p: &Vec<u32>) -> Vec<u32> {
    if path_is_plain(p) {
        crate::kernel::expr::str_copy(p)
    } else {
        name::display_str(p)
    }
}

/// con-leche: none — `display_path`'s test
pub fn path_is_plain(p: &Vec<u32>) -> bool {
    let n = p.len();
    let mut i = 0usize;
    while i < n {
        let c = p[i];
        if c == 92 || c == 34 || name::display_unsafe_char(c) {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:264-265 Part.moduleDataAddr
/// The address of a file's `ModuleData` (the root slot's).
pub fn part_module_data_addr(p: &Part) -> u64 {
    rd_u64(&p.bytes, root_slot(&p.bytes))
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:269-280 Seg
/// One file inside the region: the address its byte `0` stands for, the
/// location of its byte `0` in the region, the offsets of its first object and
/// of the end of its objects (`data_start`, `data_end`), its format version,
/// and whether its `InductiveVal`s carry the feature flags.
pub struct Seg {
    pub base: u64,
    pub off: u64,
    pub lo: u64,
    pub size: u64,
    pub ver: u8,
    pub flags: bool,
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:282-289 Region
/// **The address space of one module**: where each file is.  Deviation: the
/// bytes are not in the record; every reader takes them beside it (module note).
/// `lossy_strings` is off in every read; a failed read is read once more with
/// it on (`region_lossy`), to say whether a string that is not UTF-8 is what
/// failed it (`view::undecodable_as`).
pub struct Region {
    pub segs: Vec<Seg>,
    pub lossy_strings: bool,
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:307-317 Region.ofParts
/// What `Region.ofParts` builds: the files' bytes laid end to end and where
/// each one is.
pub struct RegionBuf {
    pub bytes: Vec<u8>,
    pub region: Region,
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:291-293 Part.seg
/// A file inside the region, at location `off`, of its base, bytes and layout.
pub fn bytes_seg(base: u64, b: &[u8], off: u64, flags: bool) -> Seg {
    Seg { base, off, lo: data_start(b), size: data_end(b), ver: rd_u8(b, 5), flags }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:291-293 Part.seg
/// A file inside the region, at location `off`.
pub fn part_seg(p: &Part, off: u64) -> Seg {
    bytes_seg(p.base, &p.bytes, off, p.flags)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:295-296 Region.single
/// The region of one file.
pub fn region_single(p: &Part) -> Region {
    let mut segs: Vec<Seg> = Vec::with_capacity(1);
    segs.push(part_seg(p, 0));
    Region { segs, lossy_strings: false }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:298-300 Region.lossy
/// The same region, a string object whose bytes are not UTF-8 read as a
/// placeholder string (`region_str_at`): the diagnosis of a failed read, never
/// a read whose result is used.  The record is copied (`Seg` is a value).
pub fn region_lossy(r: &Region) -> Region {
    let mut segs: Vec<Seg> = Vec::with_capacity(r.segs.len());
    let mut i = 0usize;
    while i < r.segs.len() {
        segs.push(Seg { base: r.segs[i].base, off: r.segs[i].off, lo: r.segs[i].lo, size: r.segs[i].size, ver: r.segs[i].ver, flags: r.segs[i].flags });
        i += 1;
    }
    Region { segs, lossy_strings: true }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:302-305 partsOrdered
/// One step of the walk: the two files do not overlap, in increasing address
/// order.  `part_of_bytes` keeps a file's base plus its size below 2^64, so that the
/// sum does not saturate.
pub fn parts_ordered(a: &Part, b: &Part) -> bool {
    sat_add(a.base, a.bytes.len() as u64) <= b.base
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:307-317 Region.ofParts
/// One file onto a region under construction.
pub fn region_push(bytes: Vec<u8>, segs: Vec<Seg>, p: &Part) -> (Vec<u8>, Vec<Seg>) {
    let mut bytes = bytes;
    let mut segs = segs;
    let off = bytes.len() as u64;
    bytes.extend_from_slice(&p.bytes);
    segs.push(part_seg(p, off));
    (bytes, segs)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:307-317 Region.ofParts
/// The region of two files of a module, in increasing address order.  Deviation:
/// upstream's array is the two spellings `region_of_parts2`, `region_of_parts3`; a
/// list of borrows is outside the extraction's nested-borrow rule (F4).
pub fn region_of_parts2(a: &Part, b: &Part) -> Result<RegionBuf, CheckError> {
    if !parts_ordered(a, b) {
        return Err(core_types::internal({ const M: [u32; 36] = [116, 104, 101, 32, 46, 111, 108, 101, 97, 110, 32, 102, 105, 108, 101, 115, 32, 111, 102, 32, 97, 32, 109, 111, 100, 117, 108, 101, 32, 111, 118, 101, 114, 108, 97, 112]; crate::kernel::core_types::code_points(&M) }));
    }
    let (bytes, segs) = region_push(Vec::with_capacity(a.bytes.len() + b.bytes.len()), Vec::with_capacity(2), a);
    let (bytes, segs) = region_push(bytes, segs, b);
    Ok(RegionBuf { bytes, region: Region { segs, lossy_strings: false } })
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:307-317 Region.ofParts
/// The region of all three files of a module, in increasing address order.
pub fn region_of_parts3(a: &Part, b: &Part, c: &Part) -> Result<RegionBuf, CheckError> {
    if !(parts_ordered(a, b) && parts_ordered(b, c)) {
        return Err(core_types::internal({ const M: [u32; 36] = [116, 104, 101, 32, 46, 111, 108, 101, 97, 110, 32, 102, 105, 108, 101, 115, 32, 111, 102, 32, 97, 32, 109, 111, 100, 117, 108, 101, 32, 111, 118, 101, 114, 108, 97, 112]; crate::kernel::core_types::code_points(&M) }));
    }
    let (bytes, segs) = region_push(Vec::with_capacity(a.bytes.len() + b.bytes.len() + c.bytes.len()), Vec::with_capacity(3), a);
    let (bytes, segs) = region_push(bytes, segs, b);
    let (bytes, segs) = region_push(bytes, segs, c);
    Ok(RegionBuf { bytes, region: Region { segs, lossy_strings: false } })
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:319-321 isScalar
/// **The scalar test**: a value that is not a pointer is `(n <<< 1) ||| 1`.
#[inline(always)]
pub fn is_scalar(v: u64) -> bool {
    v & 1 == 1
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:323-324 unbox
/// The value of a boxed scalar.
#[inline(always)]
pub fn unbox(v: u64) -> u64 {
    v >> 1
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:326-339 Region.locGo
/// `Region.loc`'s search, from the last file; `0` when no file holds an object
/// at the address.
pub fn region_loc_go(r: &Region, a: u64, i: usize) -> u64 {
    let mut i = i;
    while i > 0 {
        i -= 1;
        let base = r.segs[i].base;
        let size = r.segs[i].size;
        if base <= a && a - base < size {
            let o = a - base;
            let g = r.segs[i].off + o;
            if g % 8 == 0 && r.segs[i].lo <= o && o + 8 <= size {
                return g;
            } else {
                return 0;
            }
        }
    }
    0
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:341-349 Region.loc
/// **The location of the object at an address.**  A scalar is no address.
#[inline(always)]
pub fn region_loc(r: &Region, a: u64) -> Option<u64> {
    if is_scalar(a) {
        None
    } else {
        let g = region_loc_go(r, a, r.segs.len());
        if g == 0 {
            None
        } else {
            Some(g)
        }
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:351-358 Region.endGo
/// `Region.fileEnd`'s search.
pub fn region_end_go(r: &Region, g: u64, i: usize) -> u64 {
    let mut i = i;
    while i > 0 {
        i -= 1;
        let off = r.segs[i].off;
        let e = off + r.segs[i].size;
        if off <= g && g < e {
            return e;
        }
    }
    0
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:360-362 Region.fileEnd
/// **The end of the file a location is in.**
#[inline(always)]
pub fn region_file_end(r: &Region, g: u64) -> u64 {
    region_end_go(r, g, r.segs.len())
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:364-371 Region.segGo
/// `Region.segAt`'s search, from the last file: the index of the file whose
/// objects hold a location.  Deviation: the index, not a copy of the `Seg`.
pub fn region_seg_go(r: &Region, g: u64, i: usize) -> Option<usize> {
    let mut i = i;
    while i > 0 {
        i -= 1;
        let off = r.segs[i].off;
        if off <= g && g < off + r.segs[i].size {
            return Some(i);
        }
    }
    None
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:376-381 Region.flagsAt
/// **Whether the `InductiveVal` at a location carries the feature flags**: its
/// file's layout.
pub fn region_flags_at(r: &Region, g: u64) -> bool {
    match region_seg_go(r, g, r.segs.len()) {
        Some(i) => r.segs[i].flags,
        None => false,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:383-393 Region.rootFields
/// **The pointer fields of a `ModuleData` at a location**: five in format 2,
/// seven in formats 4 and 5 (the prefix trees `constTrie?`, `extraConstTrie?`, which
/// the reader does not read: con-leche task #655's ruling).
pub fn region_root_fields(r: &Region, g: u64) -> u64 {
    match region_seg_go(r, g, r.segs.len()) {
        Some(i) => {
            if framed(r.segs[i].ver) {
                7
            } else {
                5
            }
        }
        None => 5,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:395-400 Region.down
/// **A pointer the object at `g` holds**, followed: the location of the object
/// it points to, which must lie below `g`.
#[inline(always)]
pub fn region_down(r: &Region, g: u64, v: u64) -> Option<u64> {
    match region_loc(r, v) {
        Some(c) => {
            if c < g {
                Some(c)
            } else {
                None
            }
        }
        None => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:411-414 Region.okPtr
/// A pointer field not followed yet: a scalar, or a pointer below `g`.
#[inline(always)]
pub fn region_ok_ptr(r: &Region, g: u64, v: u64) -> bool {
    if is_scalar(v) {
        true
    } else {
        match region_down(r, g, v) {
            Some(_) => true,
            None => false,
        }
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:418-419 Region.tag
/// The header's tag byte.
#[inline(always)]
pub fn region_tag(bs: &[u8], g: u64) -> u64 {
    rd_u8(bs, g + 7) as u64
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:421-422 Region.nobjs
/// The header's `m_other` byte.
#[inline(always)]
pub fn region_nobjs(bs: &[u8], g: u64) -> u64 {
    rd_u8(bs, g + 6) as u64
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:424-426 Region.fits
/// A constructor object's pointer fields lie inside its file.
#[inline(always)]
pub fn region_fits(bs: &[u8], r: &Region, g: u64) -> bool {
    g + 8 + 8 * region_nobjs(bs, g) <= region_file_end(r, g)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:428-429 Region.fld
/// **A constructor's pointer field** `i`.
#[inline(always)]
pub fn region_fld(bs: &[u8], g: u64, i: u64) -> u64 {
    rd_u64(bs, g + 8 + 8 * i)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:431-434 Region.ptrFld
/// A pointer field, checked and returned as it is.
#[inline(always)]
pub fn region_ptr_fld(bs: &[u8], r: &Region, g: u64, i: u64) -> Option<u64> {
    let v = region_fld(bs, g, i);
    if region_ok_ptr(r, g, v) {
        Some(v)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:436-441 Region.u8
/// A one-byte scalar field: byte `k` of the scalar area.
pub fn region_u8(bs: &[u8], r: &Region, g: u64, k: u64) -> Option<u8> {
    let i = g + 8 + 8 * region_nobjs(bs, g) + k;
    if i < region_file_end(r, g) {
        Some(rd_u8(bs, i))
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:443-446 Region.u32
/// A four-byte scalar field at byte `k` of the scalar area.
pub fn region_u32(bs: &[u8], r: &Region, g: u64, k: u64) -> Option<u32> {
    let i = g + 8 + 8 * region_nobjs(bs, g) + k;
    if i + 4 <= region_file_end(r, g) {
        Some(rd_u32(bs, i))
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:448-453 Region.bool
/// A one-byte `Bool` scalar.
pub fn region_bool(bs: &[u8], r: &Region, g: u64, k: u64) -> Option<bool> {
    match region_u8(bs, r, g, k) {
        Some(0) => Some(false),
        Some(1) => Some(true),
        _ => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:455-457 Region.isCtor
/// A constructor of tag `t` with `n` pointer fields, inside its file.
#[inline(always)]
pub fn region_is_ctor(bs: &[u8], r: &Region, g: u64, t: u64, n: u64) -> bool {
    region_tag(bs, g) == t && region_nobjs(bs, g) == n && region_fits(bs, r, g)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:461 tagArray
pub const TAG_ARRAY: u64 = 246;
/// con-leche: ConLeche/Frontend/Olean/Region.lean:462 tagScalarArray
pub const TAG_SCALAR_ARRAY: u64 = 248;
/// con-leche: ConLeche/Frontend/Olean/Region.lean:463 tagString
pub const TAG_STRING: u64 = 249;
/// con-leche: ConLeche/Frontend/Olean/Region.lean:464 tagMPZ
pub const TAG_MPZ: u64 = 250;

/// con-leche: ConLeche/Frontend/Olean/Region.lean:466-471 limbsFold
/// A few limbs of a bignum, most significant first into the accumulator.
pub fn limbs_fold(b: &[u8], lo: u64, i: u64, acc: Nat) -> Nat {
    let mut i = i;
    let mut acc = acc;
    while i > 0 {
        i -= 1;
        let top = nat::shift_left(&acc, 64);
        acc = nat::add(&top, &nat::from_u64(rd_u64(b, lo + 8 * i)));
    }
    acc
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:473-486 limbs
/// **The value of the `n` limbs at `lo`**, by halves: linear per level of the
/// halving, where the fold alone is quadratic in the literal's length.
pub fn limbs(b: &[u8], lo: u64, n: u64) -> Nat {
    if n <= 16 {
        limbs_fold(b, lo, n, nat::zero())
    } else {
        let k = n / 2;
        let low = limbs(b, lo, k);
        let high = limbs(b, lo + 8 * k, n - k);
        nat::add(&low, &nat::shift_left(&high, 64 * k))
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:488-499 Region.mpzAt
/// **A bignum object** at location `c`, the address `v` pointing at it.  The
/// address sum wraps, as `UInt64`'s does.
pub fn region_mpz_at(bs: &[u8], r: &Region, c: u64, v: u64) -> Option<Nat> {
    if region_tag(bs, c) == TAG_MPZ {
        let size = rd_u32(bs, c + 12);
        let n = size as u64;
        if size < (1u32 << 31)
            && rd_u64(bs, c + 16) == v.wrapping_add(24)
            && c + 24 + 8 * n <= region_file_end(r, c)
        {
            Some(limbs(bs, c + 24, n))
        } else {
            None
        }
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:501-522 Region.bigAt
/// **A big `Nat` of format 5** at location `c` (lean4 #16240 and #17053): a
/// scalar array of one-byte elements whose size is a positive multiple of 8,
/// the number's 64-bit digits, least significant first, in the runtime's
/// normal form: the last digit not zero, and the number at least `2 ^ 63`.
/// The test `c + 24 + sz ≤ fileEnd` is taken as `c + 24 ≤ fe && sz ≤ fe - (c +
/// 24)`, which needs no saturating sum (and so no bound on the file's end).
pub fn region_big_at(bs: &[u8], r: &Region, c: u64) -> Option<Nat> {
    if region_tag(bs, c) == TAG_SCALAR_ARRAY && region_nobjs(bs, c) == 1 {
        let sz = rd_u64(bs, c + 8);
        let fe = region_file_end(r, c);
        if 8 <= sz && sz % 8 == 0 && c + 24 <= fe && sz <= fe - (c + 24) && rd_u64(bs, c + 16 + sz) != 0 {
            let n = limbs(bs, c + 24, sz / 8);
            if nat::ble(&nat::from_u64(1u64 << 63), &n) {
                Some(n)
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:523-533 Region.natP
/// **A `Nat` the object at `g` holds**: a boxed scalar, or a bignum below `g`,
/// in its file's format: a byte array in format 5 (`region_big_at`), a GMP
/// number before (`region_mpz_at`).
pub fn region_nat_p(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<Nat> {
    if is_scalar(v) {
        Some(nat::from_u64(unbox(v)))
    } else {
        match region_down(r, g, v) {
            Some(c) => region_nat_at(bs, r, c, v),
            None => None,
        }
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:523-533 Region.natP
/// `Region.natP`'s bignum at location `c`, the address `v` pointing at it, in
/// its file's format (the inner `match r.segAt c`; shared with
/// `region_nat_sat`).
pub fn region_nat_at(bs: &[u8], r: &Region, c: u64, v: u64) -> Option<Nat> {
    match region_seg_go(r, c, r.segs.len()) {
        Some(i) => {
            if r.segs[i].ver == 5 {
                region_big_at(bs, r, c)
            } else {
                region_mpz_at(bs, r, c, v)
            }
        }
        None => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:523-533 Region.natP
/// `Region.natP` where the value will be a machine word: the boxed scalar needs
/// no `Nat`, and a value that does not fit comes back as `u64::MAX` (module
/// note).
#[inline(always)]
pub fn region_nat_sat(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<u64> {
    if is_scalar(v) {
        Some(unbox(v))
    } else {
        match region_down(r, g, v) {
            Some(c) => match region_nat_at(bs, r, c, v) {
                Some(n) => Some(nat_saturate(&n)),
                None => None,
            },
            None => None,
        }
    }
}

/// con-leche: none — a `Nat` as a word, `u64::MAX` when it does not fit (module note)
pub fn nat_saturate(n: &Nat) -> u64 {
    match nat::to_u64(n) {
        Some(k) => k,
        None => u64::MAX,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:535-549 Region.strAt
/// **A string object** at location `c`, which must be valid UTF-8 (no overlong
/// form, no surrogate, nothing above U+10FFFF, no truncated sequence).  In a
/// lossy region (`region_lossy`, the diagnosis of a failed read) bytes that are
/// not UTF-8 read as a placeholder naming the object.
pub fn region_str_at(bs: &[u8], r: &Region, c: u64) -> Option<Vec<u32>> {
    if region_tag(bs, c) == TAG_STRING {
        let sz = rd_u64(bs, c + 8);
        let fe = region_file_end(r, c);
        if 1 <= sz && sat_add(c + 32, sz) <= fe && rd_u8(bs, c + 32 + sz - 1) == 0 {
            match scan_scanner::utf8_decode(bs, (c + 32) as usize, (c + 32 + sz - 1) as usize) {
                Some(s) => Some(s),
                None => {
                    if r.lossy_strings {
                        Some(not_utf8_placeholder(c))
                    } else {
                        None
                    }
                }
            }
        } else {
            None
        }
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:535-549 Region.strAt
/// The lossy read's placeholder, `<not UTF-8: object {c}>`, as code points.
pub fn not_utf8_placeholder(c: u64) -> Vec<u32> {
    const PRE: [u32; 19] = [60, 110, 111, 116, 32, 85, 84, 70, 45, 56, 58, 32, 111, 98, 106, 101, 99, 116, 32];
    let mut out: Vec<u32> = Vec::new();
    let mut k = 0usize;
    while k < 19 {
        out.push(PRE[k]);
        k += 1;
    }
    let ds = crate::kernel::core_k::nat_to_dec(c);
    let mut j = 0usize;
    while j < ds.len() {
        out.push(ds[j]);
        j += 1;
    }
    out.push(62);
    out
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:551-558 Region.bytesAt
/// **A byte array object** at location `c` (`lean_sarray_object` of one-byte
/// elements: the header, whose `m_other` byte is the element size 1, `m_size`,
/// `m_capacity`, the bytes).
pub fn region_bytes_at(bs: &[u8], r: &Region, c: u64) -> Option<Vec<u8>> {
    if region_tag(bs, c) == TAG_SCALAR_ARRAY && region_nobjs(bs, c) == 1 {
        let sz = rd_u64(bs, c + 8);
        if sat_add(c + 24, sz) <= region_file_end(r, c) {
            Some(bs[(c + 24) as usize..(c + 24 + sz) as usize].to_vec())
        } else {
            None
        }
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:560-564 Region.bytesP
/// **A `ByteArray` the object at `g` holds.**
pub fn region_bytes_p(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<Vec<u8>> {
    match region_down(r, g, v) {
        Some(c) => region_bytes_at(bs, r, c),
        None => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:566-570 Region.strP
/// **A `String` the object at `g` holds.**
pub fn region_str_p(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<Vec<u32>> {
    match region_down(r, g, v) {
        Some(c) => region_str_at(bs, r, c),
        None => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:572-580 Region.objArrayGo
/// `Region.objArray`'s loop over the elements.
pub fn region_obj_array_go(bs: &[u8], r: &Region, c: u64, lo: u64, n: u64, acc: Vec<u64>) -> Option<Vec<u64>> {
    let mut acc = acc;
    let mut i = 0u64;
    while i < n {
        match region_down(r, c, rd_u64(bs, lo + 8 * i)) {
            Some(e) => acc.push(e),
            None => return None,
        }
        i += 1;
    }
    Some(acc)
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:582-593 Region.objArray
/// **An `Array` of objects the object at `g` holds**: the elements' locations,
/// each below the array.
pub fn region_obj_array(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<Vec<u64>> {
    match region_down(r, g, v) {
        Some(c) => {
            if region_tag(bs, c) == TAG_ARRAY {
                let n = rd_u64(bs, c + 8);
                if sat_add(c + 24, sat_mul8(n)) <= region_file_end(r, c) {
                    region_obj_array_go(bs, r, c, c + 24, n, Vec::with_capacity(n as usize))
                } else {
                    None
                }
            } else {
                None
            }
        }
        None => None,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:595-609 Region.listGo
/// `Region.list`'s walk over the cells: `[]` is the scalar `0`, `a :: as` the
/// constructor `1` with two fields.
pub fn region_list_go(bs: &[u8], r: &Region, c: u64, acc: Vec<u64>) -> Option<Vec<u64>> {
    let mut c = c;
    let mut acc = acc;
    loop {
        if !region_is_ctor(bs, r, c, 1, 2) {
            return None;
        }
        match region_ptr_fld(bs, r, c, 0) {
            None => return None,
            Some(hd) => {
                acc.push(hd);
                let tl = region_fld(bs, c, 1);
                if tl == 1 {
                    return Some(acc);
                }
                match region_down(r, c, tl) {
                    Some(c2) => c = c2,
                    None => return None,
                }
            }
        }
    }
}

/// con-leche: ConLeche/Frontend/Olean/Region.lean:611-617 Region.list
/// **A `List` the object at `g` holds**: its elements, each a scalar or a
/// pointer below its cell.
pub fn region_list(bs: &[u8], r: &Region, g: u64, v: u64) -> Option<Vec<u64>> {
    if v == 1 {
        Some(Vec::new())
    } else {
        match region_down(r, g, v) {
            Some(c) => region_list_go(bs, r, c, Vec::new()),
            None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cps(s: &str) -> Vec<u32> {
        s.chars().map(|c| c as u32).collect()
    }

    /// con-leche's `OleanTests` guards of task #655: the layout a header says
    #[test]
    fn flags_layout_guards() {
        assert!(!flags_layout(2, &cps("4.36.0")));
        assert!(!flags_layout(2, &cps("4.39.0")));
        assert!(!flags_layout(4, &cps("4.37.0")));
        assert!(!flags_layout(4, &cps("4.37.1")));
        assert!(!flags_layout(4, &cps("4.37.0-rc1")));
        assert!(!flags_layout(4, &cps("4.38.0-nightly-2026-12-02")));
        assert!(flags_layout(4, &cps("4.38.0")));
        assert!(flags_layout(4, &cps("4.38.0-rc1")));
        assert!(flags_layout(4, &cps("4.38.0-nightly-2026-12-03")));
        assert!(flags_layout(4, &cps("4.37.0-pre")));
        assert!(flags_layout(4, &cps("4.37.0-rcx")));
        assert!(flags_layout(4, &cps("4.37")));
        assert!(flags_layout(4, &cps("")));
        assert!(flags_layout(4, &cps("4.38.0-nightly-2026-1-02")));
    }

    /// con-leche's `OleanTests` guards of task #659: the format a version writes
    #[test]
    fn format_of_version_guards() {
        assert_eq!(format_of_version(&cps("4.36.0")), 2);
        assert_eq!(format_of_version(&cps("4.36.0-rc2")), 2);
        assert_eq!(format_of_version(&cps("4.37.0-nightly-2026-11-17")), 2);
        assert_eq!(format_of_version(&cps("4.37.0")), 4);
        assert_eq!(format_of_version(&cps("4.37.0-rc1")), 4);
        assert_eq!(format_of_version(&cps("4.38.0-nightly-2026-11-18")), 4);
        assert_eq!(format_of_version(&cps("4.38.0-nightly-2026-12-08")), 4);
        assert_eq!(format_of_version(&cps("4.37.1")), 4);
        // format 5 from lean4 #16240 (con-leche task #665)
        assert_eq!(format_of_version(&cps("4.38.0-nightly-2026-12-09")), 5);
        assert_eq!(format_of_version(&cps("4.38.0-rc1")), 5);
        assert_eq!(format_of_version(&cps("4.38.0")), 5);
        assert_eq!(format_of_version(&cps("4.36.0-pre")), 5);
        assert_eq!(format_of_version(&cps("")), 5);
    }

    /// con-leche task #665: format 5's `InductiveVal`s always carry the flags
    #[test]
    fn flags_layout_format_5() {
        assert!(flags_layout(5, &cps("4.37.0")));
        assert!(flags_layout(5, &cps("4.38.0-nightly-2026-12-02")));
    }

    /// A one-file region over `bytes` of format `ver`, its objects from byte 0.
    fn one_seg(n: u64, ver: u8) -> Region {
        Region { segs: vec![Seg { base: 0, off: 0, lo: 0, size: n, ver, flags: false }], lossy_strings: false }
    }

    /// A format-5 big number: a scalar array of one-byte elements at 0.
    fn big_obj(digits: &[u64]) -> Vec<u8> {
        let mut b = vec![0u8; 24];
        b[6] = 1;
        b[7] = TAG_SCALAR_ARRAY as u8;
        b[8..16].copy_from_slice(&(8 * digits.len() as u64).to_le_bytes());
        for d in digits {
            b.extend_from_slice(&d.to_le_bytes());
        }
        b
    }

    /// `Region.bigAt`'s normal form (con-leche task #665)
    #[test]
    fn big_at_normal_form() {
        let b = big_obj(&[1u64 << 63]);
        let r = one_seg(b.len() as u64, 5);
        assert_eq!(region_big_at(&b, &r, 0).and_then(|n| nat::to_u64(&n)), Some(1u64 << 63));
        // below 2^63: a scalar, not a big number
        let b = big_obj(&[(1u64 << 63) - 1]);
        assert!(region_big_at(&b, &one_seg(b.len() as u64, 5), 0).is_none());
        // the top digit zero
        let b = big_obj(&[5, 0]);
        assert!(region_big_at(&b, &one_seg(b.len() as u64, 5), 0).is_none());
        // two digits
        let b = big_obj(&[0, 1]);
        let n = region_big_at(&b, &one_seg(b.len() as u64, 5), 0).unwrap();
        assert!(nat::beq(&n, &nat::shift_left(&nat::one(), 64)));
        // a size not a multiple of 8
        let mut b = big_obj(&[0, 1]);
        b[8] = 12;
        assert!(region_big_at(&b, &one_seg(b.len() as u64, 5), 0).is_none());
        // past the file's end
        let b = big_obj(&[0, 1]);
        assert!(region_big_at(&b, &one_seg(b.len() as u64 - 1, 5), 0).is_none());
    }

    /// `--olean-version`'s values (`versionString?`)
    #[test]
    fn version_string_cases() {
        assert!(version_string(&cps("4.37.0")));
        assert!(version_string(&cps("4.37.0-rc1")));
        assert!(version_string(&cps("4.38.0-nightly-2026-12-03")));
        assert!(!version_string(&cps("4.37")));
        assert!(!version_string(&cps("4.37.0-")));
        assert!(!version_string(&cps("4.37.0--rc1")));
        assert!(!version_string(&cps("4.37.0 rc1")));
        assert!(!version_string(&cps("nonsense")));
        assert!(!version_string(&cps("")));
        assert!(!version_string(&cps("4.37.0-aaaaaaaaaaaaaaaaaaaaaaaaaaaa")));
        assert!(version_string(&cps("4.37.0-aaaaaaaaaaaaaaaaaaaaaaaaa")));
    }
}
