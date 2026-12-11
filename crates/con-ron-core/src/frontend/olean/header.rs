//! `ConLeche/Frontend/Olean/Header.lean` — a module's imports from the start of
//! its file (task #142).
//!
//! The root `ModuleData` is the last object of an `.olean`, but its imports are
//! its first field and the compactor copies depth first, so the imports' names,
//! the `Import` objects and the imports array are the file's first objects.  The
//! imports can be read off a prefix of the file.
//!
//! Deviation: `importsPre` interns the names it reads, so it takes the store;
//! `b.extract 0 e` is a subslice, no copy.

use crate::arena::store::{EStore, PersTier};
use crate::frontend::olean::region;
use crate::frontend::olean::region::{Part, Region};
use crate::frontend::olean::spec;
use crate::frontend::olean::spec::{ImportRec, OleanPins, PtrRead, RdErr};
use crate::kernel::core_types::CheckError;
use crate::arena::handle::{EIdx, NIdx};
use crate::arena::env;
use crate::frontend::paths;
use crate::frontend::text;
use crate::kernel::name::{Name, NameKind};

/// con-leche: ConLeche/Frontend/Olean/Header.lean:47-54 HdrWalk
/// The outcome of the walk to the imports array.
pub enum HdrWalk {
    Found(u64, u64),
    Short,
    Bad,
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:56-57 wordUp
/// An object size rounded up to a word (`u64::MAX` past the last word, as
/// `sat_add`).
pub fn word_up(n: u64) -> u64 {
    let k = region::sat_add(n, 7);
    if k == u64::MAX {
        u64::MAX
    } else {
        k / 8 * 8
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:59-66 hdrAdv
/// The bytes an object of the import section takes at location `g`: a string
/// its `m_size` past its 32-byte header, a byte array (a bignum of format 5)
/// its `m_size` past its 24-byte header, a constructor or a GMP bignum its
/// header's `m_cs_sz`, rounded up to a word.
pub fn hdr_adv(b: &[u8], g: u64) -> u64 {
    if (region::rd_u8(b, g + 7) as u64) == region::TAG_STRING {
        word_up(region::sat_add(32, region::rd_u64(b, g + 8)))
    } else if (region::rd_u8(b, g + 7) as u64) == region::TAG_SCALAR_ARRAY {
        word_up(region::sat_add(24, region::rd_u64(b, g + 8)))
    } else {
        word_up((region::rd_u8(b, g + 4) as u64) + 256 * (region::rd_u8(b, g + 5) as u64))
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:68-85 hdrWalk
/// **The walk to the imports array** from location `g`.  The tests against the
/// size take no sum, so that they answer as `Nat`'s do whatever the size.
pub fn hdr_walk(b: &[u8], g: u64) -> HdrWalk {
    let mut g = g;
    let size = b.len() as u64;
    loop {
        if size < 16 || g > size - 16 {
            return HdrWalk::Short;
        }
        let t = region::rd_u8(b, g + 7) as u64;
        if t == region::TAG_ARRAY {
            let lo = g + 24;
            let m = region::sat_mul8(region::rd_u64(b, g + 8));
            if lo <= size && m <= size - lo {
                return HdrWalk::Found(g, lo + m);
            }
            return HdrWalk::Short;
        } else if t <= 243 || t == region::TAG_STRING || t == region::TAG_MPZ || (t == region::TAG_SCALAR_ARRAY && region::rd_u8(b, g + 6) == 1) {
            let adv = hdr_adv(b, g);
            if adv < 8 {
                return HdrWalk::Bad;
            }
            g = region::sat_add(g, adv);
        } else {
            return HdrWalk::Bad;
        }
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:89-94 safeModPre
/// **Components of a module name, each safe**: string components only, each a
/// `safe_comp` (the anonymous name has none).
pub fn safe_mod_pre(n: &Name) -> bool {
    match &n.0.kind {
        NameKind::Anonymous => true,
        NameKind::Str(p, s) => safe_mod_pre(p) && paths::safe_comp(s),
        NameKind::Num(_, _) => false,
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:96-103 safeModName
/// **A module name the checker reads files for**: one component or more, each
/// a string and a `safe_comp`.
pub fn safe_mod_name(n: &Name) -> bool {
    match &n.0.kind {
        NameKind::Str(p, s) => safe_mod_pre(p) && paths::safe_comp(s),
        _ => false,
    }
}

/// con-leche: none — `Char.quoteCore c (inString := true)`'s two hex digits
/// (`smallCharToHex`), for a character below 128.
pub fn hex_digit(d: u32) -> u32 {
    if d < 10 { 48 + d } else { 87 + d }
}

/// con-leche: none — `String.quote`: the string in double quotes, `\n`, `\t`,
/// `\\` and `\"` escaped, every other control character (and DEL) as `\x`
/// with two hex digits.
pub fn quote(s: &Vec<u32>) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(s.len() + 2);
    out.push(34);
    let mut i = 0usize;
    while i < s.len() {
        let c = s[i];
        if c == 10 {
            out.push(92);
            out.push(110);
        } else if c == 9 {
            out.push(92);
            out.push(116);
        } else if c == 92 {
            out.push(92);
            out.push(92);
        } else if c == 34 {
            out.push(92);
            out.push(34);
        } else if c <= 31 || c == 127 {
            out.push(92);
            out.push(120);
            out.push(hex_digit(c / 16));
            out.push(hex_digit(c % 16));
        } else {
            out.push(c);
        }
        i += 1;
    }
    out.push(34);
    out
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:105-110 compProblem
/// Why a component is not allowed, if it is not.
pub fn comp_problem(c: &Vec<u32>) -> Option<Vec<u32>> {
    if paths::safe_comp(c) {
        None
    } else {
        let t = text::cat({ const M: [u32; 22] = [109, 111, 100, 117, 108, 101, 32, 110, 97, 109, 101, 32, 99, 111, 109, 112, 111, 110, 101, 110, 116, 32]; crate::kernel::core_types::code_points(&M) }, &quote(c));
        Some(text::cat(t, &{ const M: [u32; 156] = [32, 105, 115, 32, 110, 111, 116, 32, 97, 108, 108, 111, 119, 101, 100, 32, 105, 110, 32, 97, 32, 109, 111, 100, 117, 108, 101, 32, 110, 97, 109, 101, 32, 40, 97, 32, 99, 111, 109, 112, 111, 110, 101, 110, 116, 32, 105, 115, 32, 49, 32, 116, 111, 32, 50, 48, 48, 32, 65, 83, 67, 73, 73, 32, 108, 101, 116, 116, 101, 114, 115, 44, 32, 100, 105, 103, 105, 116, 115, 32, 97, 110, 100, 32, 95, 32, 39, 32, 33, 32, 46, 44, 32, 110, 101, 105, 116, 104, 101, 114, 32, 115, 116, 97, 114, 116, 105, 110, 103, 32, 110, 111, 114, 32, 101, 110, 100, 105, 110, 103, 32, 119, 105, 116, 104, 32, 46, 44, 32, 97, 110, 100, 32, 110, 111, 32, 87, 105, 110, 100, 111, 119, 115, 32, 100, 101, 118, 105, 99, 101, 32, 110, 97, 109, 101, 41]; crate::kernel::core_types::code_points(&M) }))
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:112-117 modNameProblem
/// **Why a module name is not a `safe_mod_name`**, for the message; `None`
/// where it is one.
pub fn mod_name_problem(n: &Name) -> Option<Vec<u32>> {
    match &n.0.kind {
        NameKind::Anonymous => Some({ const M: [u32; 36] = [116, 104, 101, 32, 101, 109, 112, 116, 121, 32, 109, 111, 100, 117, 108, 101, 32, 110, 97, 109, 101, 32, 105, 115, 32, 110, 111, 116, 32, 97, 108, 108, 111, 119, 101, 100]; crate::kernel::core_types::code_points(&M) }),
        NameKind::Num(_, k) => {
            let t = text::cat({ const M: [u32; 22] = [109, 111, 100, 117, 108, 101, 32, 110, 97, 109, 101, 32, 99, 111, 109, 112, 111, 110, 101, 110, 116, 32]; crate::kernel::core_types::code_points(&M) }, &text::u64_str(*k));
            Some(text::cat(t, &{ const M: [u32; 43] = [44, 32, 97, 32, 110, 117, 109, 98, 101, 114, 44, 32, 105, 115, 32, 110, 111, 116, 32, 97, 108, 108, 111, 119, 101, 100, 32, 105, 110, 32, 97, 32, 109, 111, 100, 117, 108, 101, 32, 110, 97, 109, 101]; crate::kernel::core_types::code_points(&M) }))
        }
        NameKind::Str(p, s) => match &p.0.kind {
            NameKind::Anonymous => comp_problem(s),
            _ => match mod_name_problem(p) {
                Some(w) => Some(w),
                None => comp_problem(s),
            },
        },
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
/// The `nameP` of `ImportF.mapM (nameP r)`, as a pointer read.
pub struct NamePRead;

/// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
impl PtrRead for NamePRead {
    /// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
    fn rd_name(&self, pk: &OleanPins, pers: &PersTier, ar: &mut EStore, bs: &[u8], r: &Region, v: u64) -> Result<NIdx, RdErr> {
        spec::name_p(pk, pers, ar, bs, r, v)
    }

    /// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
    /// Never asked: an import holds no expression.
    fn rd_expr(&self, _pk: &OleanPins, _pers: &PersTier, _ar: &mut EStore, _bs: &[u8], _r: &Region, _v: u64) -> Result<EIdx, RdErr> {
        Err(RdErr::Bad)
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
/// `imps.mapM fun i => importSkel r i >>= ImportF.mapM (nameP r)`.
pub fn imports_read(pk: &OleanPins, pers: &PersTier, ar: &mut EStore, bs: &[u8], r: &Region, imps: &Vec<u64>) -> Result<Vec<ImportRec>, RdErr> {
    let mut out: Vec<ImportRec> = Vec::with_capacity(imps.len());
    let mut i = 0usize;
    while i < imps.len() {
        match spec::import_skel(bs, r, imps[i]) {
            None => return Err(RdErr::Bad),
            Some(sk) => match spec::import_map(&NamePRead, pk, pers, ar, bs, r, &sk) {
                Err(e) => return Err(e),
                Ok(x) => out.push(x),
            },
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:121-127 importsRaw
/// The imports array at location `c` of a region, decoded, whatever their names.
pub fn imports_raw(pk: &OleanPins, pers: &PersTier, ar: &mut EStore, bs: &[u8], r: &Region, c: u64) -> Result<Vec<ImportRec>, RdErr> {
    if region::region_tag(bs, c) != region::TAG_ARRAY {
        return Err(RdErr::Bad);
    }
    let n = region::rd_u64(bs, c + 8);
    if region::sat_add(c + 24, region::sat_mul8(n)) > region::region_file_end(r, c) {
        return Err(RdErr::Bad);
    }
    match region::region_obj_array_go(bs, r, c, c + 24, n, Vec::with_capacity(n as usize)) {
        None => Err(RdErr::Bad),
        Some(imps) => imports_read(pk, pers, ar, bs, r, &imps),
    }
}

/// con-leche: none — `imps.all (safeModName ·.module)`, each name read back
/// from its handle; a name that does not read back is the store's error.
pub fn imports_safe(pers: &PersTier, ar: &EStore, imps: &Vec<ImportRec>) -> Result<bool, CheckError> {
    let mut i = 0usize;
    while i < imps.len() {
        match env::read_name(pers, ar, &imps[i].module) {
            Err(e) => return Err(e),
            Ok(n) => {
                if !safe_mod_name(&n) {
                    return Ok(false);
                }
            }
        }
        i += 1;
    }
    Ok(true)
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:129-134 importsIn
/// **The imports array at location `c` of a region, decoded**, each import's
/// module name a `safe_mod_name`.
pub fn imports_in(pk: &OleanPins, pers: &PersTier, ar: &mut EStore, bs: &[u8], r: &Region, c: u64) -> Result<Vec<ImportRec>, RdErr> {
    match imports_raw(pk, pers, ar, bs, r, c) {
        Err(e) => Err(e),
        Ok(imps) => match imports_safe(pers, ar, &imps) {
            Err(e) => Err(RdErr::Err(e)),
            Ok(false) => Err(RdErr::Bad),
            Ok(true) => Ok(imps),
        },
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:136-145 importsPre
/// **A module's imports from the start of its exported file**: the walk to the
/// imports array, and the array decoded in the region of the bytes up to its end
/// (the base address from the header).
pub fn imports_pre(pk: &OleanPins, pers: &PersTier, ar: &mut EStore, b: &[u8]) -> Result<Vec<ImportRec>, RdErr> {
    match hdr_walk(b, region::data_start(b)) {
        HdrWalk::Found(c, e) => {
            let pre: &[u8] = &b[0..(e as usize)];
            let mut segs: Vec<region::Seg> = Vec::with_capacity(1);
            segs.push(region::bytes_seg(region::rd_u64(pre, 80), pre, 0, false));
            imports_in(pk, pers, ar, pre, &Region { segs, lossy_strings: false }, c)
        }
        _ => Err(RdErr::Bad),
    }
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:147-154 importsAtStart
/// **The imports array is where the shortcut looks for it** (upstream task
/// #648): the root `ModuleData` of `M.olean`, in that file's region, has its
/// imports field pointing at the array the walk from the file's start finds.
pub fn imports_at_start(ex: &Part) -> bool {
    let r = region::region_single(ex);
    let c = match hdr_walk(&ex.bytes, region::data_start(&ex.bytes)) {
        HdrWalk::Found(c, _) => c,
        _ => return false,
    };
    let g = match region::region_loc(&r, region::part_module_data_addr(ex)) {
        Some(g) => g,
        None => return false,
    };
    if !region::region_is_ctor(&ex.bytes, &r, g, 0, region::region_root_fields(&r, g)) {
        return false;
    }
    match region::region_loc(&r, region::region_fld(&ex.bytes, g, 0)) {
        Some(c2) => c2 == c,
        None => false,
    }
}

/// con-leche: none — `imps.findSome? fun i => modNameProblem i.module`, each
/// name read back from its handle; a name that does not read back has nothing
/// to say.
pub fn imports_problem(pers: &PersTier, ar: &EStore, imps: &Vec<ImportRec>) -> Option<Vec<u32>> {
    let mut i = 0usize;
    while i < imps.len() {
        match env::read_name(pers, ar, &imps[i].module) {
            Err(_) => return None,
            Ok(n) => match mod_name_problem(&n) {
                Some(w) => return Some(w),
                None => {}
            },
        }
        i += 1;
    }
    None
}

/// con-leche: ConLeche/Frontend/Olean/Header.lean:156-165 importsDiag
/// **Why the start of a file gives no imports, where an import's module name is
/// the reason** (`mod_name_problem`; a name that is not UTF-8 is read lossily,
/// `region::region_lossy`, and is no allowed component); `None` for every other
/// reason.
pub fn imports_diag(pk: &OleanPins, pers: &PersTier, ar: &mut EStore, b: &[u8]) -> Option<Vec<u32>> {
    match hdr_walk(b, region::data_start(b)) {
        HdrWalk::Found(c, e) => {
            let pre: &[u8] = &b[0..(e as usize)];
            let mut segs: Vec<region::Seg> = Vec::with_capacity(1);
            segs.push(region::bytes_seg(region::rd_u64(pre, 80), pre, 0, false));
            match imports_raw(pk, pers, ar, pre, &Region { segs, lossy_strings: true }, c) {
                Err(_) => None,
                Ok(imps) => imports_problem(pers, ar, &imps),
            }
        }
        _ => None,
    }
}
