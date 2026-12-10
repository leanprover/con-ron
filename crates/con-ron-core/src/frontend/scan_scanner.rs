//! `ConLeche/Frontend/Scan/Scanner.lean` — the line scanner for the
//! lean4export dialect.  The stream arrives as byte chunks and is read here
//! directly: no line `String`, no JSON DOM, no key lookups.  `scan_line_fwd`
//! decodes one line into a `scan_records::LineRec` and reports where the next
//! line begins; `export_c::apply_line` applies the record.
//!
//! **What it reads** (con-leche task #641).  A line is a JSON text (RFC 8259,
//! integers only) whose value the format schema decodes into a record; the
//! scanner does both at once, in one pass, schema-directed.  That this is
//! exactly "standard JSON, then the schema" is con-leche's theorem about its
//! own scanner (`scanLineFwd_ok_iff`, `ConLeche/Verify/Scan/Main.lean`); this
//! port is proved against that scanner, step for step
//! (`proof/ConRon/Refine2/Frontend/Scan/*`), so the theorem carries over.  A key
//! or a fixed spelling written with escapes takes a slow path that decodes it
//! (`key_of_member`, `scan_binder_info`, `scan_hints`, `scan_quoted_nat`).
//!
//! **Seven standing deviations.**
//!
//! 1. **Recursion becomes `loop`.**  Every `scan*Loop` of `Scanner.lean` is
//!    tail-recursive because Lean must prove termination from
//!    `b.size - i.toNat`; the Rust is a `while`/`loop` over the same
//!    positions (DESIGN.md §3.4's loop relaxation for this directory,
//!    task #84), and the `noProgress` guard — con-leche's "unreachable, and
//!    it is what makes the measure a theorem rather than a comment" — is kept
//!    verbatim, because in Rust it is what makes the loop terminate.  Every
//!    loop here either *is* the whole function body or has a one-line tail:
//!    Aeneas' `-loops-to-rec` copies the code after a loop into every exit,
//!    so a long tail would be copied per `break`.
//! 2. **`keyAt` keeps the first-byte switch and compares with `matchLit`.**
//!    `Scanner.lean` classifies a key by its first byte and its length and then
//!    compares the rest with an UNROLLED chain of byte literals
//!    (`lit1`…`lit14`, task #264) because a Lean string literal in that
//!    position is a heap object the code generator materialises through a
//!    `lean_obj_once` cell.  The port keeps the switch — it is what keeps
//!    `"i"` from being read as `"ie"` — and spells the compare as one
//!    `match_lit` against a `[u8; N]` constant, which a Rust build turns into
//!    an inline compare against a `.rodata` slice.  `key_at` therefore carries
//!    the citations of `keyAt` and of all ten `litN` helpers (§3.7: "several
//!    lines are allowed when a Rust item merges … Lean ones").
//!
//!    **Every literal of this module is a `[u8; N]`, never a `&str`**
//!    (task #86).  Aeneas renders a `&str` constant as `toStr "…"` and
//!    discharges `toStr`'s size bound with `by decide +native` *in the
//!    constant's own definition*, so a `&str` key table puts one
//!    `_native.decide.ax_1` per key into `#print axioms` of every theorem that
//!    reaches `scan_line_fwd` — 68 of them, counted by task #85
//!    (AENEAS_FINDINGS §3.8).  A byte array carries no axiom, costs nothing at
//!    this size (the longest key is eleven bytes), and is what F17 had already
//!    forced on the seven literals that end in a double quote.
//! 3. **The slot loop is factored out once** (`next_member`), instead of
//!    being written out per object as `Scanner.lean` does.  Each `scan_*_loop` is
//!    still its own function with its own `seen` bits and its own required
//!    mask, so it lines up with its Lean twin key for key.
//! 4. **Numbers are `u64`** and a `natVal` literal keeps its digits
//!    (`scan_records`' module note): `readNat64`/`readNatDC`/`readNatAt`
//!    collapse into one `read_nat_at` that fails with `ErrTag::IndexOverflow`
//!    rather than growing into a bignum, and `scan_quoted_nat` returns the
//!    digit BYTES.  A long literal's value is read in halves, as `readNatDC`
//!    reads it, by `nat_decimal::from_decimal` when `export_c` builds the
//!    node.
//! 5. **The port carries its own UTF-8 decoder** (task #84).  con-leche's
//!    `String.fromUTF8?` is a Lean `String` primitive; the core's `String` is
//!    a `Vec<u32>` of code points (DESIGN.md §3.3) and `str::from_utf8` is
//!    outside the subset, so `utf8_decode_onto` spells the conversion out
//!    (onto an accumulator, which is `unescape_go`'s `acc ++ s`).  It and its
//!    `utf8_decode` wrapper, and `code_points_eq` (a decoded string compared
//!    with a spelling, which Lean writes as a `match` on string literals), are
//!    the only new items of this module beyond the ones §3.4 forces.  (The encoder `utf8_of` went with con-leche's task
//!    #639: the decoder now appends code points, never bytes.)
//! 6. **The four `[{…}, …]` list loops stay four functions.**  The unverified
//!    twin shares them through a closure argument; a higher-order argument is
//!    outside the subset, and `Scanner.lean` writes the four out separately in
//!    any case, so each Lean loop keeps its own Rust function.
//! 7. **The `meta` header's seven skippers are one loop** (task #197).
//!    con-leche's mutual recursion is one frame per nesting level of the
//!    header's value; `skip_value` keeps the open brackets on an explicit
//!    stack instead, so no depth overflows the thread's stack (its doc comment
//!    has the numbers).

use crate::frontend::scan_records::{
    BinderInfoRec, CVRec, DeclRec, ErrTag, ExprRec, HintsRec, IndCtorRec,
    IndRecRec, IndTypeRec, LevelRec, LineRec, NameRec, RuleRec, ScanErr, ScanRes,
};

/// con-leche: none — `ScanErr.mk` at a byte offset; con-leche writes the
/// anonymous-constructor literal `⟨i.toNat, .tag⟩` inline at every failure
/// site of `Scan/Scanner.lean`.
pub fn err<T>(offset: usize, what: ErrTag) -> ScanRes<T> {
    Err(ScanErr { offset, what })
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:83-87 byteAt
/// The byte at `i`, or `0` past the end.  A NUL byte never occurs in the
/// dialect, so `0` is a safe "nothing here" and lookahead needs no bounds
/// check at the call site.
pub fn byte_at(b: &[u8], i: usize) -> u8 {
    if i < b.len() {
        b[i]
    } else {
        0
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:89-91 isWs
/// JSON whitespace inside a line (a newline ends the line, so it is not one
/// here).
pub fn is_ws(c: u8) -> bool {
    c == 32 || c == 9 || c == 13
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:93 isDigit
pub fn is_digit(c: u8) -> bool {
    48 <= c && c <= 57
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:95-102 skipWs
/// The first non-whitespace position at or after `i`.
pub fn skip_ws(b: &[u8], i: usize) -> usize {
    let mut i = i;
    while i < b.len() && is_ws(b[i]) {
        i += 1;
    }
    i
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:104-112 skipDigits
/// The position after the decimal digit run at `i`; `i` itself when there is
/// no digit there.
pub fn skip_digits(b: &[u8], i: usize) -> usize {
    let mut i = i;
    while i < b.len() && is_digit(b[i]) {
        i += 1;
    }
    i
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:114-135 strClose
/// The position of the closing quote of the string whose *contents* start at
/// `j`; `0` when it is unterminated or holds a raw control byte, **before or
/// after a backslash** (`0` is not a possible answer — a closing quote is at
/// least one byte past the opening one).
///
/// A control byte after a backslash is no escape the format has, so the
/// decoder would refuse it anyway; refusing it here is what keeps a line
/// inside its line (con-leche task #290: no scanner of the dialect steps over
/// a newline, so `\` + newline no longer consumes the newline).
pub fn str_close(b: &[u8], j: usize) -> usize {
    let mut j = j;
    while j < b.len() {
        let c = b[j];
        if c == 34 {
            return j;
        } else if c == 92 {
            if j + 1 < b.len() {
                if b[j + 1] < 32 {
                    return 0;
                }
                j += 2;
            } else {
                return 0;
            }
        } else if c < 32 {
            return 0;
        } else {
            j += 1;
        }
    }
    0
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:139-218 Key
/// con-leche: CHANGED since a13d9937 — re-port, re-test, re-prove scan_scanner::Key_refines, then delete this line
/// Every key of the dialect, as a no-argument enumeration.  A key outside this
/// alphabet is an error — the recogniser knows the whole format, and a key it
/// does not know is a stream it does not know.
pub enum Key {
    KUnknown,
    KAll,
    KApp,
    KArg,
    KAxiom,
    KBinderInfo,
    KBody,
    KBvar,
    KByteArrayVal,
    KCidx,
    KConst,
    KCtor,
    KCtors,
    KDef,
    KFn,
    KForallE,
    KHasEta,
    KHasLargeElim,
    KHasProjections,
    KHints,
    KI,
    KIdx,
    KIe,
    KIl,
    KImax,
    KIn,
    KInduct,
    KInductive,
    KIsImpredicative,
    KIsK,
    KIsRec,
    KIsReflexive,
    KIsUnsafe,
    KK,
    KKind,
    KLam,
    KLetE,
    KLevelParams,
    KMax,
    KMeta,
    KName,
    KNatVal,
    KNfields,
    KNondep,
    KNum,
    KNumFields,
    KNumIndices,
    KNumMinors,
    KNumMotives,
    KNumNested,
    KNumParams,
    KOpaque,
    KParam,
    KPre,
    KProj,
    KQuot,
    KRecs,
    KRegular,
    KRhs,
    KRules,
    KSafety,
    KSort,
    KStr,
    KStrVal,
    KStruct,
    KSucc,
    KThm,
    KType,
    KTypeName,
    KTypes,
    KUs,
    KValue,
}

/// con-leche: none — `Key`'s ordinal, which `key_beq` compares (DESIGN.md
/// §3.4 forbids `#[derive(PartialEq)]`)
pub fn key_code(k: &Key) -> u64 {
    match k {
        Key::KUnknown => 0,
        Key::KAll => 1,
        Key::KApp => 2,
        Key::KArg => 3,
        Key::KAxiom => 4,
        Key::KBinderInfo => 5,
        Key::KBody => 6,
        Key::KBvar => 7,
        Key::KByteArrayVal => 8,
        Key::KCidx => 9,
        Key::KConst => 10,
        Key::KCtor => 11,
        Key::KCtors => 12,
        Key::KDef => 13,
        Key::KFn => 14,
        Key::KForallE => 15,
        Key::KHasEta => 16,
        Key::KHasLargeElim => 17,
        Key::KHasProjections => 18,
        Key::KHints => 19,
        Key::KI => 20,
        Key::KIdx => 21,
        Key::KIe => 22,
        Key::KIl => 23,
        Key::KImax => 24,
        Key::KIn => 25,
        Key::KInduct => 26,
        Key::KInductive => 27,
        Key::KIsImpredicative => 28,
        Key::KIsK => 29,
        Key::KIsRec => 30,
        Key::KIsReflexive => 31,
        Key::KIsUnsafe => 32,
        Key::KK => 33,
        Key::KKind => 34,
        Key::KLam => 35,
        Key::KLetE => 36,
        Key::KLevelParams => 37,
        Key::KMax => 38,
        Key::KMeta => 39,
        Key::KName => 40,
        Key::KNatVal => 41,
        Key::KNfields => 42,
        Key::KNondep => 43,
        Key::KNum => 44,
        Key::KNumFields => 45,
        Key::KNumIndices => 46,
        Key::KNumMinors => 47,
        Key::KNumMotives => 48,
        Key::KNumNested => 49,
        Key::KNumParams => 50,
        Key::KOpaque => 51,
        Key::KParam => 52,
        Key::KPre => 53,
        Key::KProj => 54,
        Key::KQuot => 55,
        Key::KRecs => 56,
        Key::KRegular => 57,
        Key::KRhs => 58,
        Key::KRules => 59,
        Key::KSafety => 60,
        Key::KSort => 61,
        Key::KStr => 62,
        Key::KStrVal => 63,
        Key::KStruct => 64,
        Key::KSucc => 65,
        Key::KThm => 66,
        Key::KType => 67,
        Key::KTypeName => 68,
        Key::KTypes => 69,
        Key::KUs => 70,
        Key::KValue => 71,
    }
}

/// con-leche: none — `Key`'s `DecidableEq`, as a `beq`
pub fn key_beq(a: &Key, b: &Key) -> bool {
    key_code(a) == key_code(b)
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:220-242 keyTable
/// con-leche: CHANGED since a13d9937 — re-port, re-test, re-prove scan_scanner::key_of_string_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:244-248 Key.ofString
/// The key with this spelling; `KUnknown` outside the dialect.  The spelling
/// is a decoded key (`key_of_member`'s slow path: a key written
/// with escapes).
///
/// Deviation: no table.  Every spelling of `keyTable` is ASCII, so a string
/// with a code point above `0x7F` is none of them; any other string is its
/// own bytes, and `key_at` — the classifier the scanner runs on
/// a key in place — is the table lookup on those bytes (con-leche proves its
/// own `keyAt` so, `Verify/Scan/Proof/KeyTable.lean`'s `keyAt_eq`).  So the bytes
/// are laid out as a key in place, behind an opening quote at `0`, and
/// classified there.
pub fn key_of_string(s: &[u32]) -> Key {
    let n = s.len();
    let mut v: Vec<u8> = Vec::new();
    v.push(34);
    let mut k = 0usize;
    while k < n {
        let c = s[k];
        if 0x80 <= c {
            return Key::KUnknown;
        }
        v.push(c as u8);
        k += 1;
    }
    key_at(&v, 0, n)
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:257-267 matchLit
/// con-leche: ConLeche/Verify/Scan/Proof/Kit.lean:98-99 lit
/// The bytes of `lit` match `b` from `i` on.  `byte_at` reads `0` past the
/// end and no literal of the dialect holds a `0`, so a compare that runs off
/// the line is `false` — which is `matchLit`'s own out-of-bounds arm.
pub fn match_lit(b: &[u8], i: usize, lit: &[u8]) -> bool {
    let n = lit.len();
    let mut k = 0usize;
    while k < n {
        if byte_at(b, i + k) != lit[k] {
            return false;
        }
        k += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:269-285 keyEnd
/// The position of the closing quote of the key whose *contents* start at `j`;
/// `0` when there is none within the line.  A key of the dialect is plain
/// ASCII, and the scan to its quote is the loop here; a backslash hands over
/// to `str_close`, which steps over escapes.
pub fn key_end(b: &[u8], j: usize) -> usize {
    let mut j = j;
    while j < b.len() {
        let c = b[j];
        if c == 34 {
            return j;
        }
        if c == 92 {
            return str_close(b, j);
        }
        if c < 32 {
            return 0;
        }
        j += 1;
    }
    0
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:386-625 keyAt
/// con-leche: CHANGED since a13d9937 — re-port, re-test, re-prove scan_scanner::key_at_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:299-301 lit1
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:303-305 lit2
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:307-310 lit3
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:312-316 lit4
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:318-322 lit5
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:324-329 lit6
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:331-336 lit7
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:338-344 lit8
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:346-352 lit9
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:354-361 lit10
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:363-368 lit11
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:370-376 lit13
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:378-384 lit14
/// Classify the key whose opening quote is at `i` and whose contents are `kl`
/// bytes: a switch on the first byte, then on the length — which leaves at
/// most four candidates — and one `match_lit` of the whole key.  A key outside
/// the dialect is `KUnknown`, which every slot loop rejects.  Deviation 2 of
/// the module note: the switch is `keyAt`'s, the compare is one call rather
/// than an unrolled `litN` chain.
pub fn key_at(b: &[u8], i: usize, kl: usize) -> Key {
    let j = i + 1;
    match byte_at(b, j) {
        // 'a'
        97 => {
            if kl == 3 {
                const S_ALL: [u8; 3] = *b"all";
                const S_APP: [u8; 3] = *b"app";
                const S_ARG: [u8; 3] = *b"arg";
                if match_lit(b, j, &S_ALL) {
                    Key::KAll
                } else if match_lit(b, j, &S_APP) {
                    Key::KApp
                } else if match_lit(b, j, &S_ARG) {
                    Key::KArg
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_AXIOM: [u8; 5] = *b"axiom";
                if match_lit(b, j, &S_AXIOM) {
                    Key::KAxiom
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'b'
        98 => {
            if kl == 4 {
                const S_BODY: [u8; 4] = *b"body";
                const S_BVAR: [u8; 4] = *b"bvar";
                if match_lit(b, j, &S_BODY) {
                    Key::KBody
                } else if match_lit(b, j, &S_BVAR) {
                    Key::KBvar
                } else {
                    Key::KUnknown
                }
            } else if kl == 10 {
                const S_BINDERINFO: [u8; 10] = *b"binderInfo";
                if match_lit(b, j, &S_BINDERINFO) {
                    Key::KBinderInfo
                } else {
                    Key::KUnknown
                }
            } else if kl == 12 {
                const S_BYTEARRAYVAL: [u8; 12] = *b"byteArrayVal";
                if match_lit(b, j, &S_BYTEARRAYVAL) {
                    Key::KByteArrayVal
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'c'
        99 => {
            if kl == 4 {
                const S_CIDX: [u8; 4] = *b"cidx";
                const S_CTOR: [u8; 4] = *b"ctor";
                if match_lit(b, j, &S_CIDX) {
                    Key::KCidx
                } else if match_lit(b, j, &S_CTOR) {
                    Key::KCtor
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_CONST: [u8; 5] = *b"const";
                const S_CTORS: [u8; 5] = *b"ctors";
                if match_lit(b, j, &S_CONST) {
                    Key::KConst
                } else if match_lit(b, j, &S_CTORS) {
                    Key::KCtors
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'd'
        100 => {
            if kl == 3 {
                const S_DEF: [u8; 3] = *b"def";
                if match_lit(b, j, &S_DEF) {
                    Key::KDef
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'f'
        102 => {
            if kl == 2 {
                const S_FN: [u8; 2] = *b"fn";
                if match_lit(b, j, &S_FN) {
                    Key::KFn
                } else {
                    Key::KUnknown
                }
            } else if kl == 7 {
                const S_FORALLE: [u8; 7] = *b"forallE";
                if match_lit(b, j, &S_FORALLE) {
                    Key::KForallE
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'h'
        104 => {
            if kl == 5 {
                const S_HINTS: [u8; 5] = *b"hints";
                if match_lit(b, j, &S_HINTS) {
                    Key::KHints
                } else {
                    Key::KUnknown
                }
            } else if kl == 6 {
                const S_HASETA: [u8; 6] = *b"hasEta";
                if match_lit(b, j, &S_HASETA) {
                    Key::KHasEta
                } else {
                    Key::KUnknown
                }
            } else if kl == 12 {
                const S_HASLARGEELIM: [u8; 12] = *b"hasLargeElim";
                if match_lit(b, j, &S_HASLARGEELIM) {
                    Key::KHasLargeElim
                } else {
                    Key::KUnknown
                }
            } else if kl == 14 {
                const S_HASPROJECTIONS: [u8; 14] = *b"hasProjections";
                if match_lit(b, j, &S_HASPROJECTIONS) {
                    Key::KHasProjections
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'i'
        105 => {
            if kl == 1 {
                const S_I: [u8; 1] = *b"i";
                if match_lit(b, j, &S_I) {
                    Key::KI
                } else {
                    Key::KUnknown
                }
            } else if kl == 2 {
                const S_IE: [u8; 2] = *b"ie";
                const S_IL: [u8; 2] = *b"il";
                const S_IN: [u8; 2] = *b"in";
                if match_lit(b, j, &S_IE) {
                    Key::KIe
                } else if match_lit(b, j, &S_IL) {
                    Key::KIl
                } else if match_lit(b, j, &S_IN) {
                    Key::KIn
                } else {
                    Key::KUnknown
                }
            } else if kl == 3 {
                const S_IDX: [u8; 3] = *b"idx";
                const S_ISK: [u8; 3] = *b"isK";
                if match_lit(b, j, &S_IDX) {
                    Key::KIdx
                } else if match_lit(b, j, &S_ISK) {
                    Key::KIsK
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_IMAX: [u8; 4] = *b"imax";
                if match_lit(b, j, &S_IMAX) {
                    Key::KImax
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_ISREC: [u8; 5] = *b"isRec";
                if match_lit(b, j, &S_ISREC) {
                    Key::KIsRec
                } else {
                    Key::KUnknown
                }
            } else if kl == 6 {
                const S_INDUCT: [u8; 6] = *b"induct";
                if match_lit(b, j, &S_INDUCT) {
                    Key::KInduct
                } else {
                    Key::KUnknown
                }
            } else if kl == 8 {
                const S_ISUNSAFE: [u8; 8] = *b"isUnsafe";
                if match_lit(b, j, &S_ISUNSAFE) {
                    Key::KIsUnsafe
                } else {
                    Key::KUnknown
                }
            } else if kl == 9 {
                const S_INDUCTIVE: [u8; 9] = *b"inductive";
                if match_lit(b, j, &S_INDUCTIVE) {
                    Key::KInductive
                } else {
                    Key::KUnknown
                }
            } else if kl == 11 {
                const S_ISREFLEXIVE: [u8; 11] = *b"isReflexive";
                if match_lit(b, j, &S_ISREFLEXIVE) {
                    Key::KIsReflexive
                } else {
                    Key::KUnknown
                }
            } else if kl == 15 {
                const S_ISIMPREDICATIVE: [u8; 15] = *b"isImpredicative";
                if match_lit(b, j, &S_ISIMPREDICATIVE) {
                    Key::KIsImpredicative
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'k'
        107 => {
            if kl == 1 {
                const S_K: [u8; 1] = *b"k";
                if match_lit(b, j, &S_K) {
                    Key::KK
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_KIND: [u8; 4] = *b"kind";
                if match_lit(b, j, &S_KIND) {
                    Key::KKind
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'l'
        108 => {
            if kl == 3 {
                const S_LAM: [u8; 3] = *b"lam";
                if match_lit(b, j, &S_LAM) {
                    Key::KLam
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_LETE: [u8; 4] = *b"letE";
                if match_lit(b, j, &S_LETE) {
                    Key::KLetE
                } else {
                    Key::KUnknown
                }
            } else if kl == 11 {
                const S_LEVELPARAMS: [u8; 11] = *b"levelParams";
                if match_lit(b, j, &S_LEVELPARAMS) {
                    Key::KLevelParams
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'm'
        109 => {
            if kl == 3 {
                const S_MAX: [u8; 3] = *b"max";
                if match_lit(b, j, &S_MAX) {
                    Key::KMax
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_META: [u8; 4] = *b"meta";
                if match_lit(b, j, &S_META) {
                    Key::KMeta
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'n'
        110 => {
            if kl == 3 {
                const S_NUM: [u8; 3] = *b"num";
                if match_lit(b, j, &S_NUM) {
                    Key::KNum
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_NAME: [u8; 4] = *b"name";
                if match_lit(b, j, &S_NAME) {
                    Key::KName
                } else {
                    Key::KUnknown
                }
            } else if kl == 6 {
                const S_NATVAL: [u8; 6] = *b"natVal";
                const S_NONDEP: [u8; 6] = *b"nondep";
                if match_lit(b, j, &S_NATVAL) {
                    Key::KNatVal
                } else if match_lit(b, j, &S_NONDEP) {
                    Key::KNondep
                } else {
                    Key::KUnknown
                }
            } else if kl == 7 {
                const S_NFIELDS: [u8; 7] = *b"nfields";
                if match_lit(b, j, &S_NFIELDS) {
                    Key::KNfields
                } else {
                    Key::KUnknown
                }
            } else if kl == 9 {
                const S_NUMFIELDS: [u8; 9] = *b"numFields";
                const S_NUMMINORS: [u8; 9] = *b"numMinors";
                const S_NUMNESTED: [u8; 9] = *b"numNested";
                const S_NUMPARAMS: [u8; 9] = *b"numParams";
                if match_lit(b, j, &S_NUMFIELDS) {
                    Key::KNumFields
                } else if match_lit(b, j, &S_NUMMINORS) {
                    Key::KNumMinors
                } else if match_lit(b, j, &S_NUMNESTED) {
                    Key::KNumNested
                } else if match_lit(b, j, &S_NUMPARAMS) {
                    Key::KNumParams
                } else {
                    Key::KUnknown
                }
            } else if kl == 10 {
                const S_NUMINDICES: [u8; 10] = *b"numIndices";
                const S_NUMMOTIVES: [u8; 10] = *b"numMotives";
                if match_lit(b, j, &S_NUMINDICES) {
                    Key::KNumIndices
                } else if match_lit(b, j, &S_NUMMOTIVES) {
                    Key::KNumMotives
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'o'
        111 => {
            if kl == 6 {
                const S_OPAQUE: [u8; 6] = *b"opaque";
                if match_lit(b, j, &S_OPAQUE) {
                    Key::KOpaque
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'p'
        112 => {
            if kl == 3 {
                const S_PRE: [u8; 3] = *b"pre";
                if match_lit(b, j, &S_PRE) {
                    Key::KPre
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_PROJ: [u8; 4] = *b"proj";
                if match_lit(b, j, &S_PROJ) {
                    Key::KProj
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_PARAM: [u8; 5] = *b"param";
                if match_lit(b, j, &S_PARAM) {
                    Key::KParam
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'q'
        113 => {
            if kl == 4 {
                const S_QUOT: [u8; 4] = *b"quot";
                if match_lit(b, j, &S_QUOT) {
                    Key::KQuot
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'r'
        114 => {
            if kl == 3 {
                const S_RHS: [u8; 3] = *b"rhs";
                if match_lit(b, j, &S_RHS) {
                    Key::KRhs
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_RECS: [u8; 4] = *b"recs";
                if match_lit(b, j, &S_RECS) {
                    Key::KRecs
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_RULES: [u8; 5] = *b"rules";
                if match_lit(b, j, &S_RULES) {
                    Key::KRules
                } else {
                    Key::KUnknown
                }
            } else if kl == 7 {
                const S_REGULAR: [u8; 7] = *b"regular";
                if match_lit(b, j, &S_REGULAR) {
                    Key::KRegular
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 's'
        115 => {
            if kl == 3 {
                const S_STR: [u8; 3] = *b"str";
                if match_lit(b, j, &S_STR) {
                    Key::KStr
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_SORT: [u8; 4] = *b"sort";
                const S_SUCC: [u8; 4] = *b"succ";
                if match_lit(b, j, &S_SORT) {
                    Key::KSort
                } else if match_lit(b, j, &S_SUCC) {
                    Key::KSucc
                } else {
                    Key::KUnknown
                }
            } else if kl == 6 {
                const S_SAFETY: [u8; 6] = *b"safety";
                const S_STRVAL: [u8; 6] = *b"strVal";
                const S_STRUCT: [u8; 6] = *b"struct";
                if match_lit(b, j, &S_SAFETY) {
                    Key::KSafety
                } else if match_lit(b, j, &S_STRVAL) {
                    Key::KStrVal
                } else if match_lit(b, j, &S_STRUCT) {
                    Key::KStruct
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 't'
        116 => {
            if kl == 3 {
                const S_THM: [u8; 3] = *b"thm";
                if match_lit(b, j, &S_THM) {
                    Key::KThm
                } else {
                    Key::KUnknown
                }
            } else if kl == 4 {
                const S_TYPE: [u8; 4] = *b"type";
                if match_lit(b, j, &S_TYPE) {
                    Key::KType
                } else {
                    Key::KUnknown
                }
            } else if kl == 5 {
                const S_TYPES: [u8; 5] = *b"types";
                if match_lit(b, j, &S_TYPES) {
                    Key::KTypes
                } else {
                    Key::KUnknown
                }
            } else if kl == 8 {
                const S_TYPENAME: [u8; 8] = *b"typeName";
                if match_lit(b, j, &S_TYPENAME) {
                    Key::KTypeName
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'u'
        117 => {
            if kl == 2 {
                const S_US: [u8; 2] = *b"us";
                if match_lit(b, j, &S_US) {
                    Key::KUs
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        // 'v'
        118 => {
            if kl == 5 {
                const S_VALUE: [u8; 5] = *b"value";
                if match_lit(b, j, &S_VALUE) {
                    Key::KValue
                } else {
                    Key::KUnknown
                }
            } else {
                Key::KUnknown
            }
        }
        _ => Key::KUnknown,
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:627-632 valueAt
/// The position of a key's value, given the key's closing quote at `ke`: past
/// the colon, whitespace skipped on both sides.  `i` when the colon is
/// missing, which every caller rejects.
pub fn value_at(b: &[u8], i: usize, ke: usize) -> usize {
    let p = skip_ws(b, ke + 1);
    if byte_at(b, p) == 58 {
        skip_ws(b, p + 1)
    } else {
        i
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:642-646 scanBool
/// `true` or `false`.
pub fn scan_bool(b: &[u8], i: usize) -> ScanRes<bool> {
    const S_TRUE: [u8; 4] = *b"true";
    const S_FALSE: [u8; 5] = *b"false";
    if match_lit(b, i, &S_TRUE) {
        Ok((true, i + 4))
    } else if match_lit(b, i, &S_FALSE) {
        Ok((false, i + 5))
    } else {
        err(i, ErrTag::ExpectedBool)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:672-681 intEnd
/// The position after a JSON `int` at `i` — a digit run, `0` alone or not
/// starting with `0` — or `i` when there is none.  The run is taken whole, so
/// a digit after a leading `0` makes it no `int` at all (without the rule
/// `06` would read as `6`, a record the toolchain's own reader refuses).
pub fn int_end(b: &[u8], i: usize) -> usize {
    let e = skip_digits(b, i);
    if e == i {
        i
    } else if byte_at(b, i) == 48 && e != i + 1 {
        i
    } else {
        e
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:683-690 numberEnd
/// The position after a JSON number at `i` (an optional minus and an `int`;
/// the format has no fractions and no exponents), or `i` when there is none.
/// Only the header's value is read as an arbitrary number (`skip_value`).
pub fn number_end(b: &[u8], i: usize) -> usize {
    if byte_at(b, i) == 45 {
        let e = int_end(b, i + 1);
        if e == i + 1 {
            i
        } else {
            e
        }
    } else {
        int_end(b, i)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:692-699 numEnd
/// The position after a JSON number at `i` that denotes a natural number, or
/// `i` when there is none: a number with no minus, or `-0`.  A `natVal`
/// literal is a quoted decimal STRING and not a JSON number, so it does not
/// come through here.
pub fn num_end(b: &[u8], i: usize) -> usize {
    if byte_at(b, i) == 45 {
        if byte_at(b, i + 1) == 48 && !is_digit(byte_at(b, i + 2)) {
            i + 2
        } else {
            i
        }
    } else {
        int_end(b, i)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:701-708 readNatAt
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:648-660 readNat64
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:662-670 readNatDC
/// con-leche: ConLeche/Verify/Frontend/Digits.lean:33-35 digitsVal
/// The value of the number `[i, e)` that `num_end` delimited: `0` for `-0`,
/// otherwise the digit run's.  con-leche accumulates in a machine word while
/// the run is at most 18 digits and reads a longer one in halves joined by
/// `Nat` arithmetic (`readNatDC`); here the run is a `u64` and anything longer
/// is `IndexOverflow` (deviation 4 of the module note).  Only a `natVal` literal is unbounded, and it does not come through
/// here — `scan_quoted_nat` keeps its digits.
pub fn read_nat_at(b: &[u8], i: usize, e: usize) -> Result<u64, ScanErr> {
    // `-0` is the one number of two bytes that is not a digit run
    if e == i + 2 && byte_at(b, i) == 45 {
        return Ok(0);
    }
    let mut acc: u64 = 0;
    let mut k = i;
    while k < e && k < b.len() {
        let m = match acc.checked_mul(10) {
            None => {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::IndexOverflow,
                })
            }
            Some(x) => x,
        };
        match m.checked_add((b[k] - 48) as u64) {
            None => {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::IndexOverflow,
                })
            }
            Some(x) => acc = x,
        }
        k += 1;
    }
    Ok(acc)
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:710-719 hasEscape
/// Does the string body `[j, e)` contain a backslash?
pub fn has_escape(b: &[u8], j: usize, e: usize) -> bool {
    let mut j = j;
    while j < b.len() && j < e {
        if b[j] == 92 {
            return true;
        }
        j += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:721-727 hexVal
/// The value of a hexadecimal digit (shared with the specification: a
/// character class, like `isDigit`).  con-leche's value is a `Nat`; every
/// value here is below sixteen, so a `u32` holds it.
pub fn hex_val(c: u8) -> Option<u32> {
    if 48 <= c && c <= 57 {
        Some((c - 48) as u32)
    } else if 97 <= c && c <= 102 {
        Some((c - 87) as u32)
    } else if 65 <= c && c <= 70 {
        Some((c - 55) as u32)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:729-740 escChar
/// The code point a short escape `\c` stands for (RFC 8259 §7), shared with
/// the specification as `hexVal` is.
pub fn esc_char(c: u8) -> Option<u32> {
    if c == 34 {
        Some(34)
    } else if c == 92 {
        Some(92)
    } else if c == 47 {
        Some(47)
    } else if c == 98 {
        Some(8)
    } else if c == 102 {
        Some(12)
    } else if c == 110 {
        Some(10)
    } else if c == 114 {
        Some(13)
    } else if c == 116 {
        Some(9)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:742-748 hex4
/// The value of the four hexadecimal digits at `j`, by arithmetic as
/// con-leche computes it (below `0x10000`, so a `u32` holds it).
pub fn hex4(b: &[u8], j: usize) -> Option<u32> {
    let a = match hex_val(byte_at(b, j)) {
        None => return None,
        Some(x) => x,
    };
    let c = match hex_val(byte_at(b, j + 1)) {
        None => return None,
        Some(x) => x,
    };
    let d = match hex_val(byte_at(b, j + 2)) {
        None => return None,
        Some(x) => x,
    };
    let e = match hex_val(byte_at(b, j + 3)) {
        None => return None,
        Some(x) => x,
    };
    Some(((a * 16 + c) * 16 + d) * 16 + e)
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:750-758 runEnd
/// Where the run of raw bytes at `j` ends: the next backslash, or the end of
/// the array.
pub fn run_end(b: &[u8], j: usize) -> usize {
    let mut j = j;
    while j < b.len() && b[j] != 92 {
        j += 1;
    }
    j
}

/// con-leche: none — Lean's `String.fromUTF8?`, which `scanString` calls on
/// an escape-free body and `unescapeGo` on each raw run, with the decoded
/// characters appended to `out` (con-leche's `acc ++ s`).  The core's `String`
/// is a `Vec<u32>` of code points (DESIGN.md §3.3) and `str::from_utf8` is
/// outside the subset, so the validation is spelled out: continuation bytes,
/// overlong forms, the surrogate range and anything above U+10FFFF are all
/// `None`, which is exactly what the Lean primitive and Rust's own decoder
/// refuse.
pub fn utf8_decode_onto(b: &[u8], j: usize, e: usize, out: Vec<u32>) -> Option<Vec<u32>> {
    let n = if e < b.len() { e } else { b.len() };
    let mut out = out;
    let mut k = j;
    while k < n {
        let c0 = b[k];
        if c0 < 0x80 {
            out.push(c0 as u32);
            k += 1;
        } else if c0 < 0xC2 {
            return None;
        } else if c0 < 0xE0 {
            if n <= k + 1 {
                return None;
            }
            let c1 = b[k + 1];
            if c1 < 0x80 || 0xC0 <= c1 {
                return None;
            }
            out.push((((c0 as u32) & 0x1F) << 6) | ((c1 as u32) & 0x3F));
            k += 2;
        } else if c0 < 0xF0 {
            if n <= k + 2 {
                return None;
            }
            let c1 = b[k + 1];
            let c2 = b[k + 2];
            if c1 < 0x80 || 0xC0 <= c1 || c2 < 0x80 || 0xC0 <= c2 {
                return None;
            }
            let v =
                (((c0 as u32) & 0x0F) << 12) | (((c1 as u32) & 0x3F) << 6) | ((c2 as u32) & 0x3F);
            if v < 0x800 || (0xD800 <= v && v < 0xE000) {
                return None;
            }
            out.push(v);
            k += 3;
        } else if c0 < 0xF5 {
            if n <= k + 3 {
                return None;
            }
            let c1 = b[k + 1];
            let c2 = b[k + 2];
            let c3 = b[k + 3];
            if c1 < 0x80 || 0xC0 <= c1 || c2 < 0x80 || 0xC0 <= c2 || c3 < 0x80 || 0xC0 <= c3 {
                return None;
            }
            let v = (((c0 as u32) & 0x07) << 18)
                | (((c1 as u32) & 0x3F) << 12)
                | (((c2 as u32) & 0x3F) << 6)
                | ((c3 as u32) & 0x3F);
            if v < 0x10000 || 0x10FFFF < v {
                return None;
            }
            out.push(v);
            k += 4;
        } else {
            return None;
        }
    }
    Some(out)
}

/// con-leche: none — Lean's `String.fromUTF8?` on the bytes `[j, e)`:
/// `utf8_decode_onto` from the empty string.
pub fn utf8_decode(b: &[u8], j: usize, e: usize) -> Option<Vec<u32>> {
    utf8_decode_onto(b, j, e, Vec::new())
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:760-809 unescapeGo
/// Decode the string body `b` from `j` onto `acc`, the specification
/// `naiveUnescape` on the array: a raw run is validated as UTF-8 when the walk
/// reaches it, an escape adds its character, and a surrogate escape must be
/// the first half of a pair whose second half follows.  The no-escape body
/// never comes here (`scan_string` slices it instead), so this is the rare
/// path.
///
/// con-leche's `if _hj : j < j6 … else .error .noProgress` guards are its
/// termination proof's; here `j + 6` and the like are checked additions, so
/// the advance is never a wrap and the guards have nothing to catch.
pub fn unescape_go(b: &[u8], j: usize, acc: Vec<u32>) -> Result<Vec<u32>, ErrTag> {
    let mut acc = acc;
    let mut j = j;
    while j < b.len() {
        if b[j] == 92 {
            let d = byte_at(b, j + 1);
            if d == 117 {
                let u = match hex4(b, j + 2) {
                    None => return Err(ErrTag::BadEscape),
                    Some(x) => x,
                };
                let j6 = j + 6;
                if u < 0xD800 || 0xE000 <= u {
                    acc.push(u);
                    j = j6;
                } else if 0xDC00 <= u {
                    return Err(ErrTag::BadSurrogate);
                } else if byte_at(b, j6) == 92 && byte_at(b, j6 + 1) == 117 {
                    let u2 = match hex4(b, j6 + 2) {
                        None => return Err(ErrTag::BadEscape),
                        Some(x) => x,
                    };
                    if 0xDC00 <= u2 && u2 < 0xE000 {
                        acc.push(0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00));
                        j = j6 + 6;
                    } else {
                        return Err(ErrTag::BadSurrogate);
                    }
                } else {
                    return Err(ErrTag::BadSurrogate);
                }
            } else {
                match esc_char(d) {
                    Some(v) => {
                        acc.push(v);
                        j += 2;
                    }
                    None => return Err(ErrTag::BadEscape),
                }
            }
        } else {
            let k = run_end(b, j + 1);
            acc = match utf8_decode_onto(b, j, k, acc) {
                None => return Err(ErrTag::BadUtf8),
                Some(s) => s,
            };
            j = k;
        }
    }
    Ok(acc)
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:811-831 scanString
/// A JSON string at `i`: the no-escape body is sliced out of the chunk and
/// UTF-8-validated; a backslash diverts to `unescape_go`, whose failure tag is
/// the string's.  The value is the port's string, a code-point vector (§3.3).
///
/// **The decoder is handed the BODY, sliced out** (con-leche task #290): its
/// `\u` lookahead then reads nothing outside the string, so the verdict on a
/// line is the line's alone, whatever follows it.  The slice is a borrow here
/// where con-leche's `ByteArray.extract` copies; the offsets are the same
/// `0 … body.size`.
pub fn scan_string(b: &[u8], i: usize) -> ScanRes<Vec<u32>> {
    if byte_at(b, i) != 34 {
        return err(i, ErrTag::ExpectedString);
    }
    let e = str_close(b, i + 1);
    if e == 0 {
        return err(i, ErrTag::ExpectedString);
    }
    if has_escape(b, i + 1, e) {
        let body = &b[i + 1..e];
        match unescape_go(body, 0, Vec::new()) {
            Ok(s) => Ok((s, e + 1)),
            Err(t) => err(i, t),
        }
    } else {
        match utf8_decode(b, i + 1, e) {
            Some(s) => Ok((s, e + 1)),
            None => err(i, ErrTag::BadUtf8),
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:833-838 decimalValue?
/// The digits of a decimal digit string, `None` when it is empty or holds
/// anything but digits (the slow path of `scan_quoted_nat`).  Deviation 4 of
/// the module note: the digits, as bytes, not their value.
pub fn decimal_digits(s: &[u32]) -> Option<Vec<u8>> {
    let n = s.len();
    let mut out: Vec<u8> = Vec::new();
    let mut k = 0usize;
    while k < n {
        let c = s[k];
        if c < 48 || 57 < c {
            return None;
        }
        out.push(c as u8);
        k += 1;
    }
    if n == 0 {
        None
    } else {
        Some(out)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:840-853 scanQuotedNat
/// A quoted decimal (`"natVal":"12"`): digits between the quotes, read
/// without decoding; a string with escapes is decoded first.  Deviation 4 of
/// the module note: the digits, not their value — this is the dialect's one
/// unbounded number and `export_c` turns it into a `ron::Nat`.  The digits are
/// ASCII by construction, so they are the literal's text either way.
pub fn scan_quoted_nat(b: &[u8], i: usize) -> ScanRes<Vec<u8>> {
    if byte_at(b, i) != 34 {
        return err(i, ErrTag::BadNatVal);
    }
    let e = skip_digits(b, i + 1);
    if e != i + 1 && byte_at(b, e) == 34 {
        return Ok((b[i + 1..e].to_vec(), e + 1));
    }
    match scan_string(b, i) {
        Err(er) => Err(er),
        Ok((s, e2)) => match decimal_digits(&s) {
            Some(ds) => Ok((ds, e2)),
            None => err(i, ErrTag::BadNatVal),
        },
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:855-859 hexDigitValue?
/// The value of a lowercase hexadecimal digit.  Deviation: the digit is a code
/// point of the decoded string (DESIGN.md §3.3; `hex_value`'s note).
pub fn hex_digit_value(c: u32) -> Option<u8> {
    if 48 <= c && c <= 57 {
        Some((c - 48) as u8)
    } else if 97 <= c && c <= 102 {
        Some((c - 87) as u8)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:861-869 hexPairs?
/// The bytes that the pairs of lowercase hexadecimal digits from `i` on
/// denote, appended to `r`; `None` at a non-digit or an odd number of digits.
/// Deviation 1 of the module note: a loop where the cited function is a tail
/// recursion, one iteration per byte of the literal.
pub fn hex_pairs(cs: &[u32], i: usize, r: Vec<u8>) -> Option<Vec<u8>> {
    let mut i = i;
    let mut r = r;
    loop {
        if i + 1 < cs.len() {
            match hex_digit_value(cs[i]) {
                None => return None,
                Some(hi) => match hex_digit_value(cs[i + 1]) {
                    None => return None,
                    Some(lo) => {
                        r.push(16 * hi + lo);
                        i += 2;
                    }
                },
            }
        } else if i < cs.len() {
            return None;
        } else {
            return Some(r);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:871-874 hexValue?
/// The bytes that a string of pairs of lowercase hexadecimal digits denotes.
/// Deviation (DESIGN.md §3.3: a string is its code points): the code points
/// are read directly where the cited function reads `s.toUTF8`.  The answers agree: a
/// code point that is a digit is one ASCII byte, and one that is not makes
/// both `None` (the cited function's bytes of it are no digits either, and an
/// odd count is `None` in both).
pub fn hex_value(s: &[u32]) -> Option<Vec<u8>> {
    hex_pairs(s, 0, Vec::new())
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:876-884 scanQuotedHex
/// A byte array literal (`"byteArrayVal":"00ff"`, lean4#16917): a string of
/// pairs of lowercase hexadecimal digits.
pub fn scan_quoted_hex(b: &[u8], i: usize) -> ScanRes<Vec<u8>> {
    match scan_string(b, i) {
        Err(er) => Err(er),
        Ok((s, e)) => match hex_value(&s) {
            Some(v) => Ok((v, e)),
            None => err(i, ErrTag::BadByteArrayVal),
        },
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:886-892 BinderInfoRec.ofString?
/// The binder info a spelling names.  The spelling is a decoded string (the
/// slow path of `scan_binder_info`), compared as code points.
pub fn binder_info_of_string(s: &[u32]) -> Option<BinderInfoRec> {
    const S_DEFAULT: [u8; 7] = *b"default";
    const S_IMPLICIT: [u8; 8] = *b"implicit";
    const S_STRICT: [u8; 14] = *b"strictImplicit";
    const S_INST: [u8; 12] = *b"instImplicit";
    if code_points_eq(s, &S_DEFAULT) {
        Some(BinderInfoRec::Default)
    } else if code_points_eq(s, &S_IMPLICIT) {
        Some(BinderInfoRec::Implicit)
    } else if code_points_eq(s, &S_STRICT) {
        Some(BinderInfoRec::StrictImplicit)
    } else if code_points_eq(s, &S_INST) {
        Some(BinderInfoRec::InstImplicit)
    } else {
        None
    }
}

/// con-leche: none — a Lean `String` compared with a literal (`s == "default"`
/// in a `match` on string literals, `BinderInfoRec.ofString?`,
/// `HintsRec.ofString?`): the code points of `s` are the bytes of the ASCII
/// literal `lit`, one for one.
pub fn code_points_eq(s: &[u32], lit: &[u8]) -> bool {
    let n = lit.len();
    if s.len() != n {
        return false;
    }
    let mut k = 0usize;
    while k < n {
        if s[k] != lit[k] as u32 {
            return false;
        }
        k += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:894-908 scanBinderInfo
/// The four `binderInfo` spellings: compared in place, or decoded first when
/// written with escapes.
pub fn scan_binder_info(b: &[u8], i: usize) -> ScanRes<BinderInfoRec> {
    // The literals below end in the JSON string's own closing quote, so they
    // could never have been `&str` constants: Aeneas emits a `&str` constant
    // as `toStr "..."` **without escaping a double quote inside it**, and the
    // Lean that comes out does not parse (AENEAS_FINDINGS §2.1's F17, found by
    // `lake build` at task #84).  Since task #86 every literal in this file is
    // a byte array, for the second half of §3.8's reason.
    const S_DEFAULT: [u8; 8] = *b"default\"";
    const S_IMPLICIT: [u8; 9] = *b"implicit\"";
    const S_STRICT: [u8; 15] = *b"strictImplicit\"";
    const S_INST: [u8; 13] = *b"instImplicit\"";
    if byte_at(b, i) != 34 {
        err(i, ErrTag::BadBinderInfo)
    } else if match_lit(b, i + 1, &S_DEFAULT) {
        Ok((BinderInfoRec::Default, i + 9))
    } else if match_lit(b, i + 1, &S_IMPLICIT) {
        Ok((BinderInfoRec::Implicit, i + 10))
    } else if match_lit(b, i + 1, &S_STRICT) {
        Ok((BinderInfoRec::StrictImplicit, i + 16))
    } else if match_lit(b, i + 1, &S_INST) {
        Ok((BinderInfoRec::InstImplicit, i + 14))
    } else {
        match scan_string(b, i) {
            Err(er) => Err(er),
            Ok((s, e)) => match binder_info_of_string(&s) {
                Some(bi) => Ok((bi, e)),
                None => err(i, ErrTag::BadBinderInfo),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:910-920 keyOfMember
/// The key of the member whose key's opening quote is at `i` and closing quote
/// at `ke`: classified in place (`key_at`), or — when that does not know it,
/// which a key written with escapes never is — decoded and looked up by its
/// spelling (`scan_records::key_of_string`).
pub fn key_of_member(b: &[u8], i: usize, ke: usize) -> Key {
    let k = key_at(b, i, ke - (i + 1));
    if !key_beq(&k, &Key::KUnknown) {
        return k;
    }
    let body = &b[i + 1..ke];
    match unescape_go(body, 0, Vec::new()) {
        Ok(s) => key_of_string(&s),
        Err(_) => Key::KUnknown,
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:924-952 scanNatListLoop
/// `[n, …]`, the shape every index list of the format has.  `want_item` is
/// JSON's own alternation: no empty member, no trailing comma.
pub fn scan_nat_list_loop(b: &[u8], i: usize) -> ScanRes<Vec<u64>> {
    let mut i = i;
    let mut acc: Vec<u64> = Vec::new();
    let mut want_item = true;
    loop {
        if i >= b.len() {
            return err(i, ErrTag::ExpectedList);
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 93 {
            if want_item && acc.len() != 0 {
                return err(i, ErrTag::ExpectedList);
            }
            return Ok((acc, i + 1));
        } else if c == 44 {
            if want_item {
                return err(i, ErrTag::ExpectedList);
            }
            i += 1;
            want_item = true;
        } else if is_digit(c) || c == 45 {
            if !want_item {
                return err(i, ErrTag::ExpectedList);
            }
            let e = num_end(b, i);
            if e == i {
                return err(i, ErrTag::ExpectedNat);
            }
            let x = match read_nat_at(b, i, e) {
                Err(er) => return Err(er),
                Ok(p) => p,
            };
            acc.push(x);
            i = e;
            want_item = false;
        } else {
            return err(i, ErrTag::ExpectedList);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:954-956 scanNatList
pub fn scan_nat_list(b: &[u8], i: usize) -> ScanRes<Vec<u64>> {
    if byte_at(b, i) == 91 {
        scan_nat_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:960-964 HintsRec.ofString?
/// The reducibility hint a spelling names (the slow path of `scan_hints`).
pub fn hints_of_string(s: &[u32]) -> Option<HintsRec> {
    const S_ABBREV: [u8; 6] = *b"abbrev";
    const S_OPAQUE: [u8; 6] = *b"opaque";
    if code_points_eq(s, &S_ABBREV) {
        Some(HintsRec::Abbrev)
    } else if code_points_eq(s, &S_OPAQUE) {
        Some(HintsRec::Opaque)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:966-997 scanHints
/// A definition's `hints`: `"abbrev"`, `"opaque"` or `{"regular":n}`.
pub fn scan_hints(b: &[u8], i: usize) -> ScanRes<HintsRec> {
    // The literals below end in the JSON string's own closing quote, so they
    // could never have been `&str` constants: Aeneas emits a `&str` constant
    // as `toStr "..."` **without escaping a double quote inside it**, and the
    // Lean that comes out does not parse (AENEAS_FINDINGS §2.1's F17, found by
    // `lake build` at task #84).  Since task #86 every literal in this file is
    // a byte array, for the second half of §3.8's reason.
    const S_ABBREV: [u8; 7] = *b"abbrev\"";
    const S_OPAQUE: [u8; 7] = *b"opaque\"";
    if byte_at(b, i) == 34 {
        if match_lit(b, i + 1, &S_ABBREV) {
            Ok((HintsRec::Abbrev, i + 8))
        } else if match_lit(b, i + 1, &S_OPAQUE) {
            Ok((HintsRec::Opaque, i + 8))
        } else {
            match scan_string(b, i) {
                Err(er) => Err(er),
                Ok((s, e)) => match hints_of_string(&s) {
                    Some(h) => Ok((h, e)),
                    None => err(i, ErrTag::BadHints),
                },
            }
        }
    } else if byte_at(b, i) == 123 {
        let p = skip_ws(b, i + 1);
        if byte_at(b, p) != 34 {
            return err(i, ErrTag::BadHints);
        }
        let ke = key_end(b, p + 1);
        if ke == 0 {
            return err(p, ErrTag::BadHints);
        }
        match key_of_member(b, p, ke) {
            Key::KRegular => {
                let v = value_at(b, p, ke);
                if v == p {
                    return err(p, ErrTag::ExpectedColon);
                }
                let e = num_end(b, v);
                if e == v {
                    return err(v, ErrTag::ExpectedNat);
                }
                let n = match read_nat_at(b, v, e) {
                    Err(er) => return Err(er),
                    Ok(x) => x,
                };
                let q = skip_ws(b, e);
                if byte_at(b, q) == 125 {
                    Ok((HintsRec::Regular(n), q + 1))
                } else {
                    err(q, ErrTag::ExpectedComma)
                }
            }
            _ => err(p, ErrTag::BadHints),
        }
    } else {
        err(i, ErrTag::BadHints)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1019-1040 skipValue
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1042-1049 skipArrayRest
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1051-1059 skipElements
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1061-1071 skipAfterElement
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1073-1080 skipObjectRest
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1082-1101 skipMembers
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1103-1113 skipAfterMember
/// Skip a JSON value at `i`: the position after it, `0` when it is not
/// there.  The `meta` header's value is checked to be a JSON value — strings
/// strictly, as everywhere, integers only, arrays and objects balanced, all
/// inside the line — and skipped: it carries the exporter's name and version
/// and nothing the checker reads.  A string in the value is decoded by
/// `scan_string` (and dropped), so the strict string rules are one code path.
///
/// **Deviation (task #197): one loop with an explicit stack, not seven
/// mutually recursive functions.**  con-leche's seven skippers recurse once
/// per nesting level of the value, on a 1 GiB thread stack; the Rust frames
/// of a one-to-one port were larger, so a header nested some 13.5 million
/// levels deep (a 27 MB line) overflowed the stack where con-leche, at about
/// 33.5 million, still accepted.  A loop over an explicit stack has no such
/// limit and costs one byte of heap per open bracket.  `open` holds the open
/// containers, innermost last (`true` an array, `false` an object), and
/// `mode` says which of con-leche's productions the loop is in at `i`:
///
/// * `0` — a value at `i` (`skipValue`); `[`/`{` push and go on with the
///   first element (`skipArrayRest` → `skipElements`) or the first member
///   (`skipObjectRest` → `skipMembers`);
/// * `1` — a member's key at `i`, inside the innermost object
///   (`skipMembers`, up to its value);
/// * `2` — a value ended just before `i` (never `0`): what the innermost
///   container does next (`skipAfterElement`/`skipAfterMember`, a `]`/`}`
///   pops), or `i` itself when no container is open.
///
/// A failure anywhere is `0` for the whole value, as each con-leche skipper
/// passes a nested `0` up.  The local progress guards are kept; the two that
/// compare a container's position with the end of a NESTED value
/// (`skipElements`' and `skipMembers`' `i < e`) are dropped, because a value
/// read at `j` that is not `0` ends after `j` (con-leche's own
/// `skip_all`; `Scan/Str.lean`'s `skipValue_gt`), so they always hold.
pub fn skip_value(b: &[u8], i: usize) -> usize {
    const S_ULL: [u8; 3] = *b"ull";
    const S_RUE: [u8; 3] = *b"rue";
    const S_ALSE: [u8; 4] = *b"alse";
    let mut open: Vec<bool> = Vec::new();
    let mut i = i;
    let mut mode: u8 = 0;
    loop {
        if mode == 0 {
            if i >= b.len() {
                return 0;
            }
            let c = b[i];
            if c == 34 {
                match scan_string(b, i) {
                    Ok((_s, e)) => {
                        i = e;
                        mode = 2;
                    }
                    Err(_) => return 0,
                }
            } else if c == 91 {
                let j = skip_ws(b, i + 1);
                if byte_at(b, j) == 93 {
                    i = j + 1;
                    mode = 2;
                } else if i + 1 <= j {
                    open.push(true);
                    i = j;
                } else {
                    return 0;
                }
            } else if c == 123 {
                let j = skip_ws(b, i + 1);
                if byte_at(b, j) == 125 {
                    i = j + 1;
                    mode = 2;
                } else if i + 1 <= j {
                    open.push(false);
                    i = j;
                    mode = 1;
                } else {
                    return 0;
                }
            } else if c == 110 {
                if match_lit(b, i + 1, &S_ULL) {
                    i += 4;
                    mode = 2;
                } else {
                    return 0;
                }
            } else if c == 116 {
                if match_lit(b, i + 1, &S_RUE) {
                    i += 4;
                    mode = 2;
                } else {
                    return 0;
                }
            } else if c == 102 {
                if match_lit(b, i + 1, &S_ALSE) {
                    i += 5;
                    mode = 2;
                } else {
                    return 0;
                }
            } else {
                let e = number_end(b, i);
                if e == i {
                    return 0;
                }
                i = e;
                mode = 2;
            }
        } else if mode == 1 {
            if byte_at(b, i) != 34 {
                return 0;
            }
            match scan_string(b, i) {
                Err(_) => return 0,
                Ok((_s, e)) => {
                    let j = skip_ws(b, e);
                    if byte_at(b, j) != 58 {
                        return 0;
                    }
                    let k = skip_ws(b, j + 1);
                    if i < k && i < b.len() {
                        i = k;
                        mode = 0;
                    } else {
                        return 0;
                    }
                }
            }
        } else {
            let n = open.len();
            if n == 0 {
                return i;
            }
            let arr = open[n - 1];
            let j = skip_ws(b, i);
            let c = byte_at(b, j);
            if c == 44 {
                let k = skip_ws(b, j + 1);
                if i < k && i < b.len() {
                    i = k;
                    mode = if arr { 0 } else { 1 };
                } else {
                    return 0;
                }
            } else if c == (if arr { 93 } else { 125 }) {
                open.resize(n - 1, false);
                i = j + 1;
            } else {
                return 0;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The objects
// ---------------------------------------------------------------------------

/// con-leche: none — one step of the slot loop every `scan*Loop` of
/// `Scan/Scanner.lean` writes out inline, factored once (module note,
/// deviation 3).
pub enum Member {
    /// the closing brace, `i` on it
    Close,
    /// a key: its classification, the position of its opening quote (the
    /// `noProgress` guard's `i`), and the position of its value
    Key(Key, usize, usize),
}

/// con-leche: none — the member step every `scan*Loop` of `Scan/Scanner.lean`
/// writes out inline (its `keyEnd`/`valueAt`/`keyOfMember` head), factored
/// once (module note, deviation 3).
/// The skeleton of every object's slot loop: skip whitespace, stop at `}`,
/// take JSON's own alternation at `,`, and classify the key at `"`.  Key order
/// is therefore irrelevant, a key outside the dialect is an error, and the
/// caller's closing-brace arm checks that every key its record kind requires
/// has been seen.  The position and `want_member` are threaded through the
/// RESULT — con-leche passes them as parameters of a tail call, and §3.4
/// reserves `&mut` for the parse state — so the caller's closing-brace arm
/// reads the same `wantMember` con-leche reads there.
pub fn next_member(
    b: &[u8],
    i: usize,
    want_member: bool,
) -> Result<(Member, usize, bool), ScanErr> {
    let mut i = i;
    let mut want_member = want_member;
    loop {
        if i >= b.len() {
            return Err(ScanErr {
                offset: i,
                what: ErrTag::ExpectedComma,
            });
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 125 {
            return Ok((Member::Close, i, want_member));
        } else if c == 44 {
            if want_member {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::ExpectedKey,
                });
            }
            i += 1;
            want_member = true;
        } else if c == 34 {
            if !want_member {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::ExpectedComma,
                });
            }
            let ke = key_end(b, i + 1);
            if ke == 0 {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::ExpectedKey,
                });
            }
            let v = value_at(b, i, ke);
            if v == i {
                return Err(ScanErr {
                    offset: i,
                    what: ErrTag::ExpectedColon,
                });
            }
            return Ok((
                Member::Key(key_of_member(b, i, ke), i, v),
                i,
                want_member,
            ));
        } else {
            return Err(ScanErr {
                offset: i,
                what: ErrTag::ExpectedComma,
            });
        }
    }
}

/// con-leche: none — the duplicate-key test every slot of every `scan*Loop`
/// of `Scan/Scanner.lean` opens with (`if (seen &&& bit) != 0 then .err
/// ⟨i.toNat, .duplicateKey⟩`).
pub fn dup(seen: u32, bit: u32) -> bool {
    seen & bit != 0
}

/// con-leche: none — the `noProgress` guard every slot of every `scan*Loop`
/// of `Scan/Scanner.lean` closes with (`if _hj : i < e then … else .err
/// ⟨i.toNat, .noProgress⟩`).  Unreachable — a scanner consumes at least the
/// byte it dispatched on — and it is what makes the Rust loops terminate.
pub fn prog(ks: usize, e: usize) -> bool {
    ks < e
}

/// con-leche: none — the `numEnd`/`readNatAt`/`noProgress` chain every
/// `Nat`-valued slot of every `scan*Loop` of `Scan/Scanner.lean` writes out.
pub fn slot_nat(b: &[u8], ks: usize, v: usize) -> ScanRes<u64> {
    let e = num_end(b, v);
    if e == v {
        return err(v, ErrTag::ExpectedNat);
    }
    if !prog(ks, e) {
        return err(ks, ErrTag::NoProgress);
    }
    match read_nat_at(b, v, e) {
        Err(er) => Err(er),
        Ok(x) => Ok((x, e)),
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1134-1182 scanStrNameLoop
pub fn scan_str_name_loop(b: &[u8], i: usize) -> ScanRes<NameRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut pre: u64 = 0;
    let mut s: Vec<u32> = Vec::new();
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 3 != 3 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((NameRec::Str(pre, s), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KPre => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    pre = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KStr => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_string(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    s = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1184-1188 scanStrName
/// `{"pre":p,"str":s}` — a name-table entry's string payload.
pub fn scan_str_name(b: &[u8], i: usize) -> ScanRes<NameRec> {
    if byte_at(b, i) == 123 {
        scan_str_name_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1190-1237 scanNumNameLoop
pub fn scan_num_name_loop(b: &[u8], i: usize) -> ScanRes<NameRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut n: u64 = 0;
    let mut pre: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 3 != 3 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((NameRec::Num(pre, n), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KI => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KPre => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    pre = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1239-1243 scanNumName
/// `{"i":n,"pre":p}` — a name-table entry's numeric payload.
pub fn scan_num_name(b: &[u8], i: usize) -> ScanRes<NameRec> {
    if byte_at(b, i) == 123 {
        scan_num_name_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1245-1292 scanAppExprLoop
pub fn scan_app_expr_loop(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut arg: u64 = 0;
    let mut fnx: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 3 != 3 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((ExprRec::App(fnx, arg), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KArg => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    arg = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KFn => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    fnx = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1294-1298 scanAppExpr
/// `{"arg":A,"fn":F}` — 80 % of every stream's lines.
pub fn scan_app_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_app_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1300-1366 scanLamExprLoop
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1374-1440 scanForallExprLoop
/// The two binder loops are one function here: `Scanner.lean`'s two copies
/// differ only in the constructor they return (con-leche's schema shares them
/// too, one field table for both).  `lam` selects the constructor.
pub fn scan_binder_expr_loop(b: &[u8], i: usize, lam: bool) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut bi = BinderInfoRec::Default;
    let mut bd: u64 = 0;
    let mut nm: u64 = 0;
    let mut ty: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 15 != 15 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    if lam {
                        ExprRec::Lam(nm, bi, ty, bd)
                    } else {
                        ExprRec::ForallE(nm, bi, ty, bd)
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KBinderInfo => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_binder_info(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    bi = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KBody => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    bd = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1368-1372 scanLamExpr
/// A `lam` binder.
pub fn scan_lam_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_binder_expr_loop(b, i + 1, true)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1442-1446 scanForallExpr
/// A `forallE` binder.
pub fn scan_forall_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_binder_expr_loop(b, i + 1, false)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1448-1523 scanLetExprLoop
pub fn scan_let_expr_loop(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut bd: u64 = 0;
    let mut nm: u64 = 0;
    let mut nd = false;
    let mut ty: u64 = 0;
    let mut vl: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 27 != 27 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((ExprRec::LetE(nm, ty, vl, bd, nd), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KBody => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    bd = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KNondep => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    nd = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KValue => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    vl = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1525-1529 scanLetExpr
/// A `letE` binder.
pub fn scan_let_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_let_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1531-1579 scanConstExprLoop
pub fn scan_const_expr_loop(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut nm: u64 = 0;
    let mut us: Vec<u64> = Vec::new();
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 3 != 3 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((ExprRec::Const(nm, us), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KName => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KUs => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    us = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1581-1585 scanConstExpr
/// `{"name":N,"us":[…]}`.
pub fn scan_const_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_const_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1587-1643 scanProjExprLoop
pub fn scan_proj_expr_loop(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut ix: u64 = 0;
    let mut st: u64 = 0;
    let mut tn: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 7 != 7 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((ExprRec::Proj(tn, ix, st), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KIdx => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ix = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KStruct => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    st = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KTypeName => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    tn = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1645-1649 scanProjExpr
/// `{"idx":i,"struct":S,"typeName":T}`.
pub fn scan_proj_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_proj_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1651-1707 scanRuleLoop
pub fn scan_rule_loop(b: &[u8], i: usize) -> ScanRes<RuleRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut ct: u64 = 0;
    let mut nf: u64 = 0;
    let mut rhs: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 7 != 7 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    RuleRec {
                        ctor: ct,
                        nfields: nf,
                        rhs,
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KCtor => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ct = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KNfields => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nf = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KRhs => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    rhs = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1709-1713 scanRule
/// One recursor rule of an inductive record.
pub fn scan_rule(b: &[u8], i: usize) -> ScanRes<RuleRec> {
    if byte_at(b, i) == 123 {
        scan_rule_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1715-1741 scanRuleListLoop
/// The `[{…}, …]` loop of Rule records.  Task #84 un-merges the four object
/// list loops the unverified twin shares through a closure: a higher-order
/// argument is outside the Aeneas subset (DESIGN.md §3.4), and `Fast.lean`
/// writes the four out separately anyway, so each Lean loop gets its own
/// Rust function and the refinement is one theorem per Lean declaration.
pub fn scan_rule_list_loop(b: &[u8], i: usize) -> ScanRes<Vec<RuleRec>> {
    let mut i = i;
    let mut acc: Vec<RuleRec> = Vec::new();
    let mut want_item = true;
    loop {
        if i >= b.len() {
            return err(i, ErrTag::ExpectedList);
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 93 {
            if want_item && acc.len() != 0 {
                return err(i, ErrTag::ExpectedList);
            }
            return Ok((acc, i + 1));
        } else if c == 44 {
            if want_item {
                return err(i, ErrTag::ExpectedList);
            }
            i += 1;
            want_item = true;
        } else if c == 123 {
            if !want_item {
                return err(i, ErrTag::ExpectedList);
            }
            let (x, e) = match scan_rule(b, i) {
                Err(er) => return Err(er),
                Ok(p) => p,
            };
            if !prog(i, e) {
                return err(i, ErrTag::NoProgress);
            }
            acc.push(x);
            i = e;
            want_item = false;
        } else {
            return err(i, ErrTag::ExpectedList);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1743-1747 scanRules
/// The `[…]` of Rule records.
pub fn scan_rules(b: &[u8], i: usize) -> ScanRes<Vec<RuleRec>> {
    if byte_at(b, i) == 91 {
        scan_rule_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1749-1882 scanIndRecLoop
pub fn scan_ind_rec_loop(b: &[u8], i: usize) -> ScanRes<IndRecRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut is_uns = false;
    let mut kf = false;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut n_idx: u64 = 0;
    let mut n_min: u64 = 0;
    let mut n_mot: u64 = 0;
    let mut n_p: u64 = 0;
    let mut rules: Vec<RuleRec> = Vec::new();
    let mut ty: u64 = 0;
    let mut al: Vec<u64> = Vec::new();
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 2047 != 2047 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    IndRecRec {
                        cv: CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        is_unsafe: is_uns,
                        k: kf,
                        num_indices: n_idx,
                        num_minors: n_min,
                        num_motives: n_mot,
                        num_params: n_p,
                        rules,
                        all: al,
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    al = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KIsUnsafe => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_uns = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KK => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    kf = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                Key::KNumIndices => {
                    if dup(seen, 32) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_idx = x;
                    seen |= 32;
                    i = e;
                    want_member = false;
                }
                Key::KNumMinors => {
                    if dup(seen, 64) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_min = x;
                    seen |= 64;
                    i = e;
                    want_member = false;
                }
                Key::KNumMotives => {
                    if dup(seen, 128) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_mot = x;
                    seen |= 128;
                    i = e;
                    want_member = false;
                }
                Key::KNumParams => {
                    if dup(seen, 256) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_p = x;
                    seen |= 256;
                    i = e;
                    want_member = false;
                }
                Key::KRules => {
                    if dup(seen, 512) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_rules(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    rules = x;
                    seen |= 512;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 1024) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 1024;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1884-1888 scanIndRec
/// One member of an inductive record's `recs`.
pub fn scan_ind_rec(b: &[u8], i: usize) -> ScanRes<IndRecRec> {
    if byte_at(b, i) == 123 {
        scan_ind_rec_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1890-1916 scanIndRecListLoop
/// The `[{…}, …]` loop of IndRec records.
pub fn scan_ind_rec_list_loop(b: &[u8], i: usize) -> ScanRes<Vec<IndRecRec>> {
    let mut i = i;
    let mut acc: Vec<IndRecRec> = Vec::new();
    let mut want_item = true;
    loop {
        if i >= b.len() {
            return err(i, ErrTag::ExpectedList);
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 93 {
            if want_item && acc.len() != 0 {
                return err(i, ErrTag::ExpectedList);
            }
            return Ok((acc, i + 1));
        } else if c == 44 {
            if want_item {
                return err(i, ErrTag::ExpectedList);
            }
            i += 1;
            want_item = true;
        } else if c == 123 {
            if !want_item {
                return err(i, ErrTag::ExpectedList);
            }
            let (x, e) = match scan_ind_rec(b, i) {
                Err(er) => return Err(er),
                Ok(p) => p,
            };
            if !prog(i, e) {
                return err(i, ErrTag::NoProgress);
            }
            acc.push(x);
            i = e;
            want_item = false;
        } else {
            return err(i, ErrTag::ExpectedList);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1918-1922 scanIndRecs
/// The `[…]` of IndRec records.
pub fn scan_ind_recs(b: &[u8], i: usize) -> ScanRes<Vec<IndRecRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_rec_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1924-2103 scanIndTypeLoop
pub fn scan_ind_type_loop(b: &[u8], i: usize) -> ScanRes<IndTypeRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut ctors: Vec<u64> = Vec::new();
    let mut is_rec = false;
    let mut is_uns = false;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut n_idx: u64 = 0;
    let mut n_nest: u64 = 0;
    let mut n_p: u64 = 0;
    let mut ty: u64 = 0;
    let mut al: Vec<u64> = Vec::new();
    let mut f_i: Option<bool> = None;
    let mut f_k: Option<bool> = None;
    let mut f_p: Option<bool> = None;
    let mut f_e: Option<bool> = None;
    let mut f_l: Option<bool> = None;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 2039 != 2039 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    IndTypeRec {
                        cv: CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        ctors,
                        is_rec,
                        is_unsafe: is_uns,
                        num_indices: n_idx,
                        num_nested: n_nest,
                        num_params: n_p,
                        all: al,
                        is_impredicative: f_i,
                        is_k: f_k,
                        has_projections: f_p,
                        has_eta: f_e,
                        has_large_elim: f_l,
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    al = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KCtors => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    ctors = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KIsRec => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_rec = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KIsReflexive => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KIsUnsafe => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_uns = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 32) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 32;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 64) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 64;
                    i = e;
                    want_member = false;
                }
                Key::KNumIndices => {
                    if dup(seen, 128) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_idx = x;
                    seen |= 128;
                    i = e;
                    want_member = false;
                }
                Key::KNumNested => {
                    if dup(seen, 256) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_nest = x;
                    seen |= 256;
                    i = e;
                    want_member = false;
                }
                Key::KNumParams => {
                    if dup(seen, 512) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_p = x;
                    seen |= 512;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 1024) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 1024;
                    i = e;
                    want_member = false;
                }
                Key::KIsImpredicative => {
                    if dup(seen, 2048) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    f_i = Some(x);
                    seen |= 2048;
                    i = e;
                    want_member = false;
                }
                Key::KIsK => {
                    if dup(seen, 4096) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    f_k = Some(x);
                    seen |= 4096;
                    i = e;
                    want_member = false;
                }
                Key::KHasProjections => {
                    if dup(seen, 8192) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    f_p = Some(x);
                    seen |= 8192;
                    i = e;
                    want_member = false;
                }
                Key::KHasEta => {
                    if dup(seen, 16384) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    f_e = Some(x);
                    seen |= 16384;
                    i = e;
                    want_member = false;
                }
                Key::KHasLargeElim => {
                    if dup(seen, 32768) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    f_l = Some(x);
                    seen |= 32768;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2105-2110 scanIndType
/// One member of an inductive record's `types`.
pub fn scan_ind_type(b: &[u8], i: usize) -> ScanRes<IndTypeRec> {
    if byte_at(b, i) == 123 {
        scan_ind_type_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2112-2138 scanIndTypeListLoop
/// The `[{…}, …]` loop of IndType records.
pub fn scan_ind_type_list_loop(b: &[u8], i: usize) -> ScanRes<Vec<IndTypeRec>> {
    let mut i = i;
    let mut acc: Vec<IndTypeRec> = Vec::new();
    let mut want_item = true;
    loop {
        if i >= b.len() {
            return err(i, ErrTag::ExpectedList);
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 93 {
            if want_item && acc.len() != 0 {
                return err(i, ErrTag::ExpectedList);
            }
            return Ok((acc, i + 1));
        } else if c == 44 {
            if want_item {
                return err(i, ErrTag::ExpectedList);
            }
            i += 1;
            want_item = true;
        } else if c == 123 {
            if !want_item {
                return err(i, ErrTag::ExpectedList);
            }
            let (x, e) = match scan_ind_type(b, i) {
                Err(er) => return Err(er),
                Ok(p) => p,
            };
            if !prog(i, e) {
                return err(i, ErrTag::NoProgress);
            }
            acc.push(x);
            i = e;
            want_item = false;
        } else {
            return err(i, ErrTag::ExpectedList);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2140-2144 scanIndTypes
/// The `[…]` of IndType records.
pub fn scan_ind_types(b: &[u8], i: usize) -> ScanRes<Vec<IndTypeRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_type_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2146-2251 scanIndCtorLoop
pub fn scan_ind_ctor_loop(b: &[u8], i: usize) -> ScanRes<IndCtorRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut is_uns = false;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut n_f: u64 = 0;
    let mut n_p: u64 = 0;
    let mut ty: u64 = 0;
    let mut ci: Option<u64> = None;
    let mut ind: Option<u64> = None;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 252 != 252 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    IndCtorRec {
                        cv: CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        is_unsafe: is_uns,
                        num_fields: n_f,
                        num_params: n_p,
                        cidx: ci,
                        induct: ind,
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KCidx => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ci = Some(x);
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KInduct => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ind = Some(x);
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KIsUnsafe => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_uns = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                Key::KNumFields => {
                    if dup(seen, 32) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_f = x;
                    seen |= 32;
                    i = e;
                    want_member = false;
                }
                Key::KNumParams => {
                    if dup(seen, 64) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    n_p = x;
                    seen |= 64;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 128) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 128;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2253-2259 scanIndCtor
/// One member of an inductive record's `ctors`.  `cidx` and `induct` are the
/// format's redundant fields and are optional in the dialect.
pub fn scan_ind_ctor(b: &[u8], i: usize) -> ScanRes<IndCtorRec> {
    if byte_at(b, i) == 123 {
        scan_ind_ctor_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2261-2287 scanIndCtorListLoop
/// The `[{…}, …]` loop of IndCtor records.
pub fn scan_ind_ctor_list_loop(b: &[u8], i: usize) -> ScanRes<Vec<IndCtorRec>> {
    let mut i = i;
    let mut acc: Vec<IndCtorRec> = Vec::new();
    let mut want_item = true;
    loop {
        if i >= b.len() {
            return err(i, ErrTag::ExpectedList);
        }
        let c = b[i];
        if is_ws(c) {
            i += 1;
        } else if c == 93 {
            if want_item && acc.len() != 0 {
                return err(i, ErrTag::ExpectedList);
            }
            return Ok((acc, i + 1));
        } else if c == 44 {
            if want_item {
                return err(i, ErrTag::ExpectedList);
            }
            i += 1;
            want_item = true;
        } else if c == 123 {
            if !want_item {
                return err(i, ErrTag::ExpectedList);
            }
            let (x, e) = match scan_ind_ctor(b, i) {
                Err(er) => return Err(er),
                Ok(p) => p,
            };
            if !prog(i, e) {
                return err(i, ErrTag::NoProgress);
            }
            acc.push(x);
            i = e;
            want_item = false;
        } else {
            return err(i, ErrTag::ExpectedList);
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2289-2293 scanIndCtors
/// The `[…]` of IndCtor records.
pub fn scan_ind_ctors(b: &[u8], i: usize) -> ScanRes<Vec<IndCtorRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_ctor_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2295-2362 scanAxiomDeclLoop
pub fn scan_axiom_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut is_uns = false;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut ty: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 15 != 15 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    DeclRec::Ax(
                        CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        is_uns,
                    ),
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KIsUnsafe => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_uns = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2364-2368 scanAxiomDecl
/// An `axiom` record.
pub fn scan_axiom_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_axiom_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2370-2465 scanDefDeclLoop
pub fn scan_def_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut hints = HintsRec::Regular(0);
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut safety: Vec<u32> = Vec::new();
    let mut ty: u64 = 0;
    let mut vl: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 124 != 124 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    DeclRec::Defn(
                        CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        vl,
                        hints,
                        safety,
                    ),
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KHints => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_hints(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    hints = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KSafety => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_string(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    safety = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 32) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 32;
                    i = e;
                    want_member = false;
                }
                Key::KValue => {
                    if dup(seen, 64) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    vl = x;
                    seen |= 64;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2467-2473 scanDefDecl
/// A `def` record.  A missing `hints` field is `regular 0` — hints steer only
/// the unfolding order of lazy delta, so any default is behaviourally safe.
pub fn scan_def_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_def_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2475-2550 scanThmDeclLoop
pub fn scan_thm_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut ty: u64 = 0;
    let mut vl: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 30 != 30 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    DeclRec::Thm(
                        CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        vl,
                    ),
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KValue => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    vl = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2552-2556 scanThmDecl
/// A `thm` record.
pub fn scan_thm_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_thm_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2558-2643 scanOpaqueDeclLoop
pub fn scan_opaque_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut is_uns = false;
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut ty: u64 = 0;
    let mut vl: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 62 != 62 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    DeclRec::Opaq(
                        CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        vl,
                        is_uns,
                    ),
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KIsUnsafe => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    is_uns = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                Key::KValue => {
                    if dup(seen, 32) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    vl = x;
                    seen |= 32;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2645-2649 scanOpaqueDecl
/// An `opaque` record.
pub fn scan_opaque_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_opaque_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2651-2718 scanQuotDeclLoop
pub fn scan_quot_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut kind: Vec<u32> = Vec::new();
    let mut lps: Vec<u64> = Vec::new();
    let mut nm: u64 = 0;
    let mut ty: u64 = 0;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 15 != 15 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((
                    DeclRec::Quot(
                        CVRec {
                            name: nm,
                            level_params: lps,
                            ty,
                        },
                        kind,
                    ),
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KKind => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_string(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    kind = x;
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KLevelParams => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    lps = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KName => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    nm = x;
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KType => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    ty = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2720-2724 scanQuotDecl
/// A `quot` record.
pub fn scan_quot_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_quot_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2726-2803 scanIndDeclLoop
pub fn scan_ind_decl_loop(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut ctors: Vec<IndCtorRec> = Vec::new();
    let mut recs: Vec<IndRecRec> = Vec::new();
    let mut types: Vec<IndTypeRec> = Vec::new();
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && seen != 0 {
                    return err(i, ErrTag::ExpectedKey);
                }
                if seen & 26 != 26 {
                    return err(i, ErrTag::MissingKey);
                }
                return Ok((DeclRec::Ind(types, ctors, recs), i + 1));
            }
            Member::Key(k, ks, v) => match k {
                Key::KAll => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 1;
                    i = e;
                    want_member = false;
                }
                Key::KCtors => {
                    if dup(seen, 2) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_ind_ctors(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    ctors = x;
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KIsUnsafe => {
                    if dup(seen, 4) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (_x, e) = match scan_bool(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    seen |= 4;
                    i = e;
                    want_member = false;
                }
                Key::KRecs => {
                    if dup(seen, 8) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_ind_recs(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    recs = x;
                    seen |= 8;
                    i = e;
                    want_member = false;
                }
                Key::KTypes => {
                    if dup(seen, 16) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (x, e) = match scan_ind_types(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    types = x;
                    seen |= 16;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2805-2809 scanIndDecl
/// An `inductive` record: three arrays of member records.
pub fn scan_ind_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_ind_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

// ---------------------------------------------------------------------------
// The line
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2822-2829 LinePayload
/// A line's payload, before it is matched with its index key.  A line carries
/// at most one index key (`in`/`il`/`ie`) and exactly one payload key; the
/// payload keys of the three table kinds are disjoint, so the payload is read
/// before it is known which table it belongs to and the two are matched at the
/// closing brace.
pub enum LinePayload {
    Absent,
    Name(NameRec),
    Level(LevelRec),
    Expr(ExprRec),
    Decl(DeclRec),
    Header,
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2831-2833 LinePayload.isAbsent
pub fn line_payload_is_absent(p: &LinePayload) -> bool {
    match p {
        LinePayload::Absent => true,
        _ => false,
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2835-2991 scanLineLoop
/// con-leche: CHANGED since a13d9937 — re-port, re-test, re-prove scan_scanner::scan_line_loop_refines, then delete this line
/// con-leche: ConLeche/Verify/Scan/Proof/LineFold.lean:24-28 IdxKey
/// The members of one line.  `idx_kind` is `0` for none, `1` for `in`, `2` for
/// `il`, `3` for `ie` (`Naive.lean` spells the same thing as an `IdxKey`
/// enumeration).  The closing brace's match of payload against index key is a
/// nested `match` where con-leche matches a pair, so that the extraction sees
/// one scrutinee per level.
pub fn scan_line_loop(b: &[u8], i: usize) -> ScanRes<LineRec> {
    let mut i = i;
    let mut want_member = true;
    let mut idx_kind: u8 = 0;
    let mut idx: u64 = 0;
    let mut pl = LinePayload::Absent;
    loop {
        let (mem, ni, nw) = match next_member(b, i, want_member) {
            Err(er) => return Err(er),
            Ok(p) => p,
        };
        i = ni;
        want_member = nw;
        match mem {
            Member::Close => {
                if want_member && (idx_kind != 0 || !line_payload_is_absent(&pl)) {
                    return err(i, ErrTag::ExpectedKey);
                }
                return match pl {
                    LinePayload::Name(r) => {
                        if idx_kind == 1 {
                            Ok((LineRec::Name(idx, r), i + 1))
                        } else {
                            err(i, ErrTag::MixedKeys)
                        }
                    }
                    LinePayload::Level(r) => {
                        if idx_kind == 2 {
                            Ok((LineRec::Level(idx, r), i + 1))
                        } else {
                            err(i, ErrTag::MixedKeys)
                        }
                    }
                    LinePayload::Expr(r) => {
                        if idx_kind == 3 {
                            Ok((LineRec::Expr(idx, r), i + 1))
                        } else {
                            err(i, ErrTag::MixedKeys)
                        }
                    }
                    LinePayload::Decl(d) => {
                        if idx_kind == 0 {
                            Ok((LineRec::Decl(d), i + 1))
                        } else {
                            err(i, ErrTag::MixedKeys)
                        }
                    }
                    LinePayload::Header => {
                        if idx_kind == 0 {
                            Ok((LineRec::Header, i + 1))
                        } else {
                            err(i, ErrTag::MixedKeys)
                        }
                    }
                    LinePayload::Absent => err(i, ErrTag::MissingKey),
                };
            }
            Member::Key(k, ks, v) => match k {
                Key::KIn | Key::KIl | Key::KIe => {
                    if idx_kind != 0 {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (n, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    idx_kind = match k {
                        Key::KIn => 1,
                        Key::KIl => 2,
                        _ => 3,
                    };
                    idx = n;
                    i = e;
                    want_member = false;
                }
                Key::KBvar | Key::KSort | Key::KSucc | Key::KParam => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (n, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    pl = match k {
                        Key::KBvar => LinePayload::Expr(ExprRec::Bvar(n)),
                        Key::KSort => LinePayload::Expr(ExprRec::Sort(n)),
                        Key::KSucc => LinePayload::Level(LevelRec::Succ(n)),
                        _ => LinePayload::Level(LevelRec::Param(n)),
                    };
                    i = e;
                    want_member = false;
                }
                Key::KMax | Key::KImax => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (us, e) = match scan_nat_list(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if us.len() != 2 {
                        return err(v, ErrTag::ExpectedList);
                    }
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = if key_beq(&k, &Key::KMax) {
                        LinePayload::Level(LevelRec::Max(us[0], us[1]))
                    } else {
                        LinePayload::Level(LevelRec::Imax(us[0], us[1]))
                    };
                    i = e;
                    want_member = false;
                }
                Key::KStr | Key::KNum => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (r, e) = if key_beq(&k, &Key::KStr) {
                        match scan_str_name(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        }
                    } else {
                        match scan_num_name(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        }
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Name(r);
                    i = e;
                    want_member = false;
                }
                Key::KApp | Key::KLam | Key::KForallE | Key::KLetE | Key::KConst | Key::KProj => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (r, e) = match k {
                        Key::KApp => match scan_app_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KLam => match scan_lam_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KForallE => match scan_forall_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KLetE => match scan_let_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KConst => match scan_const_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        _ => match scan_proj_expr(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Expr(r);
                    i = e;
                    want_member = false;
                }
                Key::KNatVal => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (n, e) = match scan_quoted_nat(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Expr(ExprRec::NatVal(n));
                    i = e;
                    want_member = false;
                }
                Key::KStrVal => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (s, e) = match scan_string(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Expr(ExprRec::StrVal(s));
                    i = e;
                    want_member = false;
                }
                Key::KByteArrayVal => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (bytes, e) = match scan_quoted_hex(b, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Expr(ExprRec::ByteArrayVal(bytes));
                    i = e;
                    want_member = false;
                }
                Key::KAxiom
                | Key::KDef
                | Key::KThm
                | Key::KOpaque
                | Key::KQuot
                | Key::KInductive => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let (d, e) = match k {
                        Key::KAxiom => match scan_axiom_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KDef => match scan_def_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KThm => match scan_thm_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KOpaque => match scan_opaque_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        Key::KQuot => match scan_quot_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                        _ => match scan_ind_decl(b, v) {
                            Err(er) => return Err(er),
                            Ok(p) => p,
                        },
                    };
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Decl(d);
                    i = e;
                    want_member = false;
                }
                Key::KMeta => {
                    if !line_payload_is_absent(&pl) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    if byte_at(b, v) != 123 {
                        return err(v, ErrTag::ExpectedObject);
                    }
                    let e = skip_value(b, v);
                    if e == 0 {
                        return err(v, ErrTag::ExpectedObject);
                    }
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
                    pl = LinePayload::Header;
                    i = e;
                    want_member = false;
                }
                _ => return err(ks, ErrTag::UnknownKey),
            },
        }
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2993-3014 scanLineFwd
/// One line of the stream from `i`: the record, and **the position after its
/// newline** — or `0` when the buffer ran out before a newline did, which
/// tells the driver that these bytes are an incomplete tail to carry into the
/// next chunk rather than a line (a continue position is never `0`: it is at
/// least one past the newline).  Anything between the record's closing brace
/// and the newline other than whitespace is an error, and so is a line that is
/// not a record (a blank one included).
pub fn scan_line_fwd(b: &[u8], i: usize) -> ScanRes<LineRec> {
    let s = skip_ws(b, i);
    if byte_at(b, s) != 123 {
        return err(s, ErrTag::ExpectedObject);
    }
    let (r, j) = match scan_line_loop(b, s + 1) {
        Err(er) => return Err(er),
        Ok(p) => p,
    };
    let p = skip_ws(b, j);
    if byte_at(b, p) == 10 {
        Ok((r, p + 1))
    } else if b.len() <= p {
        Ok((r, 0))
    } else {
        err(p, ErrTag::Trailing)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:3016-3025 newlineFrom
/// Is there a newline at or after `i`?  Asked only when a line failed to
/// scan, to tell a malformed record from one a chunk boundary cut in half.
pub fn newline_from(b: &[u8], i: usize) -> bool {
    let mut k = i;
    while k < b.len() {
        if b[k] == 10 {
            return true;
        }
        k += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::scan_records::scan_err_render;

    #[test]
    fn key_eq_is_by_ordinal() {
        assert!(key_beq(&Key::KValue, &Key::KValue));
        assert!(!key_beq(&Key::KValue, &Key::KUs));
    }

    fn s(v: &[u32]) -> String {
        v.iter().filter_map(|c| char::from_u32(*c)).collect()
    }

    fn one(line: &str) -> LineRec {
        let b = line.as_bytes();
        match scan_line_fwd(b, 0) {
            Ok((r, _)) => r,
            Err(e) => panic!("{}: {}", line, s(&scan_err_render(&e))),
        }
    }

    fn bad(line: &str) -> ErrTag {
        let b = line.as_bytes();
        match scan_line_fwd(b, 0) {
            Ok(_) => panic!("{}: expected a failure", line),
            Err(e) => e.what,
        }
    }

    fn is_tag(line: &str, t: ErrTag) {
        let got = bad(line);
        assert!(
            core::mem::discriminant(&got) == core::mem::discriminant(&t),
            "{}: {}, wanted {}",
            line,
            s(&crate::frontend::scan_records::err_tag_describe(&got)),
            s(&crate::frontend::scan_records::err_tag_describe(&t))
        );
    }

    /// The key alphabet: every key of the dialect classifies, and a key one
    /// byte off does not (the `"i"`/`"ie"` confusion `keyAt`'s
    /// first-byte-and-length switch exists to rule out).
    #[test]
    fn keys_classify() {
        for (t, k) in [
            ("\"i\"", Key::KI),
            ("\"ie\"", Key::KIe),
            ("\"in\"", Key::KIn),
            ("\"il\"", Key::KIl),
            ("\"isRec\"", Key::KIsRec),
            ("\"isReflexive\"", Key::KIsReflexive),
            ("\"numMotives\"", Key::KNumMotives),
            ("\"levelParams\"", Key::KLevelParams),
            ("\"binderInfo\"", Key::KBinderInfo),
            ("\"idx\"", Key::KIdx),
            ("\"isK\"", Key::KIsK),
            ("\"isk\"", Key::KUnknown),
            ("\"hasEta\"", Key::KHasEta),
            ("\"isImpredicative\"", Key::KIsImpredicative),
            ("\"iex\"", Key::KUnknown),
            ("\"\"", Key::KUnknown),
        ] {
            let b = t.as_bytes();
            let ke = key_end(b, 1);
            assert!(key_beq(&key_at(b, 0, ke - 1), &k), "{}", t);
        }
    }

    /// Every key of the alphabet round-trips through `key_at`, and no key is
    /// classified as another's (the whole table, not a sample).
    #[test]
    fn every_key_of_the_alphabet_classifies() {
        let spellings = [
            "all",
            "app",
            "arg",
            "axiom",
            "binderInfo",
            "body",
            "bvar",
            "cidx",
            "const",
            "ctor",
            "ctors",
            "def",
            "fn",
            "forallE",
            "hasEta",
            "hasLargeElim",
            "hasProjections",
            "hints",
            "i",
            "idx",
            "ie",
            "il",
            "imax",
            "in",
            "induct",
            "inductive",
            "isImpredicative",
            "isK",
            "isRec",
            "isReflexive",
            "isUnsafe",
            "k",
            "kind",
            "lam",
            "letE",
            "levelParams",
            "max",
            "meta",
            "name",
            "natVal",
            "nfields",
            "nondep",
            "num",
            "numFields",
            "numIndices",
            "numMinors",
            "numMotives",
            "numNested",
            "numParams",
            "opaque",
            "param",
            "pre",
            "proj",
            "quot",
            "recs",
            "regular",
            "rhs",
            "rules",
            "safety",
            "sort",
            "str",
            "strVal",
            "struct",
            "succ",
            "thm",
            "type",
            "typeName",
            "types",
            "us",
            "value",
        ];
        let mut codes: Vec<u64> = Vec::new();
        for sp in spellings.iter() {
            let line = format!("\"{}\"", sp);
            let b = line.as_bytes();
            let ke = key_end(b, 1);
            let k = key_at(b, 0, ke - 1);
            assert!(!key_beq(&k, &Key::KUnknown), "{} is unknown", sp);
            let c = key_code(&k);
            assert!(!codes.contains(&c), "{} collides", sp);
            codes.push(c);
            // one byte longer or shorter is not this key
            let longer = format!("\"{}x\"", sp);
            let lb = longer.as_bytes();
            let lke = key_end(lb, 1);
            assert!(!key_beq(&key_at(lb, 0, lke - 1), &k), "{}x classifies", sp);
        }
        assert_eq!(codes.len(), 70);
    }

    /// The three table kinds and a declaration, in the raw exporter's key
    /// order (payload first) and in reverse — the recogniser is
    /// order-insensitive.
    #[test]
    fn lines_scan_in_any_key_order() {
        assert!(matches!(
            one("{\"str\":{\"pre\":0,\"str\":\"Nat\"},\"in\":1}\n"),
            LineRec::Name(1, NameRec::Str(0, _))
        ));
        assert!(matches!(
            one("{\"in\":1,\"str\":{\"str\":\"Nat\",\"pre\":0}}\n"),
            LineRec::Name(1, NameRec::Str(0, _))
        ));
        assert!(matches!(
            one("{\"num\":{\"i\":7,\"pre\":2},\"in\":3}\n"),
            LineRec::Name(3, NameRec::Num(2, 7))
        ));
        assert!(matches!(
            one("{\"succ\":4,\"il\":5}\n"),
            LineRec::Level(5, LevelRec::Succ(4))
        ));
        assert!(matches!(
            one("{\"imax\":[1,2],\"il\":6}\n"),
            LineRec::Level(6, LevelRec::Imax(1, 2))
        ));
        assert!(matches!(
            one("{\"app\":{\"arg\":1,\"fn\":7},\"ie\":8}\n"),
            LineRec::Expr(8, ExprRec::App(7, 1))
        ));
        assert!(matches!(
            one("{\"ie\":9,\"natVal\":\"123456789012345678901234\"}\n"),
            LineRec::Expr(9, ExprRec::NatVal(_))
        ));
        assert!(matches!(
            one("{\"meta\":{\"exporter\":{\"name\":\"lean4export\"}}}\n"),
            LineRec::Header
        ));
        // a blank line is no record (con-leche task #641: the scanner refuses
        // it, where a `Blank` record used to be refused by the placement)
        is_tag("   \n", ErrTag::ExpectedObject);
        is_tag("\n", ErrTag::ExpectedObject);
    }

    /// A `natVal` literal keeps its digit BYTES (task #84's change to
    /// `scan_records`: the one unbounded number of the dialect).
    #[test]
    fn nat_val_keeps_its_digits() {
        match one("{\"ie\":9,\"natVal\":\"123456789012345678901234\"}\n") {
            LineRec::Expr(_, ExprRec::NatVal(d)) => {
                assert_eq!(d, b"123456789012345678901234".to_vec());
            }
            _ => panic!("not a natVal"),
        }
    }

    /// A binder line: `binderInfo` and `name` are required and kept in the
    /// record (con-leche task #641); a `pw` field (task #119: the binder datum
    /// is gone) is an unknown key.
    #[test]
    fn binder_lines() {
        assert!(matches!(
            one("{\"forallE\":{\"binderInfo\":\"instImplicit\",\"body\":2,\"name\":3,\"type\":4},\"ie\":5}\n"),
            LineRec::Expr(5, ExprRec::ForallE(3, BinderInfoRec::InstImplicit, 4, 2))
        ));
        assert!(matches!(
            one("{\"letE\":{\"body\":2,\"name\":3,\"nondep\":true,\"type\":4,\"value\":6},\"ie\":5}\n"),
            LineRec::Expr(5, ExprRec::LetE(3, 4, 6, 2, true))
        ));
        is_tag(
            "{\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":0,\"type\":4,\"pw\":[1,2]},\"ie\":5}\n",
            ErrTag::UnknownKey,
        );
        is_tag(
            "{\"lam\":{\"binderInfo\":\"weird\",\"body\":2,\"name\":0,\"type\":4},\"ie\":5}\n",
            ErrTag::BadBinderInfo,
        );
        is_tag(
            "{\"lam\":{\"body\":2,\"name\":0,\"type\":4},\"ie\":5}\n",
            ErrTag::MissingKey,
        );
    }

    /// Every way a line can be malformed that the dialect names.
    #[test]
    fn malformed_lines() {
        is_tag("[1,2]\n", ErrTag::ExpectedObject);
        is_tag("{\"nope\":1}\n", ErrTag::UnknownKey);
        is_tag("{\"in\":1,\"in\":2}\n", ErrTag::DuplicateKey);
        is_tag("{\"in\":1}\n", ErrTag::MissingKey);
        is_tag("{\"in\":1,\"succ\":2}\n", ErrTag::MixedKeys);
        is_tag("{\"in\" 1}\n", ErrTag::ExpectedColon);
        is_tag("{\"in\":1,}\n", ErrTag::ExpectedKey);
        is_tag("{\"in\":1 \"il\":2}\n", ErrTag::ExpectedComma);
        is_tag("{\"ie\":1,\"sort\":x}\n", ErrTag::ExpectedNat);
        is_tag("{\"ie\":06,\"sort\":1}\n", ErrTag::ExpectedNat);
        is_tag("{\"ie\":1,\"us\":[1,]}\n", ErrTag::UnknownKey);
        is_tag(
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[1,]}}\n",
            ErrTag::ExpectedList,
        );
        is_tag("{\"ie\":1,\"strVal\":\"\\q\"}\n", ErrTag::BadEscape);
        is_tag("{\"ie\":1,\"sort\":1} x\n", ErrTag::Trailing);
        // §3.3's machine-word split: a stream index too large is a failure,
        // never a truncation.  (A `natVal` literal of the same size is fine.)
        is_tag(
            "{\"ie\":99999999999999999999,\"sort\":1}\n",
            ErrTag::IndexOverflow,
        );
    }

    /// lean4#16917's byte array literal: lowercase hex pairs, in any key
    /// order, possibly empty; an odd count, an uppercase digit or a non-digit
    /// is `BadByteArrayVal`.
    #[test]
    fn byte_array_val() {
        match one("{\"ie\":3,\"byteArrayVal\":\"00ff7a\"}\n") {
            LineRec::Expr(3, ExprRec::ByteArrayVal(v)) => assert_eq!(v, vec![0, 255, 122]),
            _ => panic!("not a byteArrayVal"),
        }
        match one("{\"byteArrayVal\":\"\",\"ie\":4}\n") {
            LineRec::Expr(4, ExprRec::ByteArrayVal(v)) => assert!(v.is_empty()),
            _ => panic!("not a byteArrayVal"),
        }
        is_tag("{\"ie\":1,\"byteArrayVal\":\"abc\"}\n", ErrTag::BadByteArrayVal);
        is_tag("{\"ie\":1,\"byteArrayVal\":\"AB\"}\n", ErrTag::BadByteArrayVal);
        is_tag("{\"ie\":1,\"byteArrayVal\":\"0g\"}\n", ErrTag::BadByteArrayVal);
    }

    /// The string codec: the escapes the dialect has, the surrogate pair rule,
    /// and the failures con-leche's task #639 made rejects: a lone or broken
    /// surrogate (`BadSurrogate`), raw bytes that are not UTF-8 (`BadUtf8`).
    #[test]
    fn string_escapes() {
        let got = |t: &str| -> Vec<u32> {
            let line = format!("{{\"ie\":1,\"strVal\":\"{}\"}}\n", t);
            match one(&line) {
                LineRec::Expr(_, ExprRec::StrVal(v)) => v,
                _ => panic!("not a strVal"),
            }
        };
        assert_eq!(got("a\\nb"), vec!['a' as u32, 10, 'b' as u32]);
        assert_eq!(
            got("\\\\\\\"\\/\\b\\f\\r\\t"),
            vec![92, 34, 47, 8, 12, 13, 9]
        );
        assert_eq!(got("\\u0041"), vec![0x41]);
        assert_eq!(got("\\ud83d\\ude00"), vec![0x1F600]);
        assert_eq!(got("\\uD83D\\uDE00"), vec![0x1F600]);
        // a literal multi-byte sequence beside an escape: the run is
        // validated as a whole, so this decodes as one code point
        assert_eq!(got("é\\n"), vec![0xE9, 10]);
        // and without any escape at all, the slice path
        assert_eq!(got("é"), vec![0xE9]);
        // three- and four-byte literals, on both paths
        assert_eq!(got("→"), vec![0x2192]);
        assert_eq!(got("→\\n"), vec![0x2192, 10]);
        assert_eq!(got("😀"), vec![0x1F600]);
        let tag = |body: &[u8]| -> ErrTag {
            let mut line: Vec<u8> = b"{\"ie\":1,\"strVal\":\"".to_vec();
            line.extend_from_slice(body);
            line.extend_from_slice(b"\"}\n");
            match scan_line_fwd(&line, 0) {
                Err(e) => e.what,
                Ok(_) => panic!("accepted {:?}", body),
            }
        };
        let is = |body: &[u8], want: ErrTag| {
            assert!(
                core::mem::discriminant(&tag(body)) == core::mem::discriminant(&want),
                "{:?}",
                body
            );
        };
        // the six lone-surrogate shapes of con-leche's `ScanTests`
        is(b"\\ud800", ErrTag::BadSurrogate);
        is(b"\\ude00", ErrTag::BadSurrogate);
        is(b"\\ud800x", ErrTag::BadSurrogate);
        is(b"\\ud800\\u0041", ErrTag::BadSurrogate);
        is(b"\\ude00\\ud83d", ErrTag::BadSurrogate);
        is(b"\\ud800\\ud800", ErrTag::BadSurrogate);
        // a high surrogate before a broken escape is the escape's failure
        is(b"\\ud800\\uzzzz", ErrTag::BadEscape);
        is(b"\\q", ErrTag::BadEscape);
        // raw bytes that are not UTF-8, beside an escape and without one
        is(b"\xff\\n", ErrTag::BadUtf8);
        is(b"\xc0\x80", ErrTag::BadUtf8);
        // the leftmost failure decides
        is(b"\xff\\ud800", ErrTag::BadUtf8);
        is(b"\\ud800\xff", ErrTag::BadSurrogate);
    }

    /// The port's own UTF-8 decoder is Rust's own on every input the scanner
    /// can hand it, valid or not (deviation 5 of the module note).
    #[test]
    fn utf8_decode_agrees_with_the_toolchain() {
        let cases: Vec<Vec<u8>> = vec![
            vec![],
            b"plain ascii".to_vec(),
            vec![0xC3, 0xA9],             // é
            vec![0xE2, 0x86, 0x92],       // →
            vec![0xF0, 0x9F, 0x98, 0x80], // 😀
            vec![0x80],                   // a bare continuation byte
            vec![0xC0, 0x80],             // an overlong NUL
            vec![0xC1, 0xBF],             // an overlong DEL
            vec![0xE0, 0x80, 0x80],       // an overlong three-byte form
            vec![0xED, 0xA0, 0x80],       // a surrogate
            vec![0xF4, 0x90, 0x80, 0x80], // above U+10FFFF
            vec![0xF5, 0x80, 0x80, 0x80], // an impossible lead
            vec![0xC3],                   // a truncated two-byte form
            vec![0xE2, 0x86],             // a truncated three-byte form
            vec![0xF0, 0x9F, 0x98],       // a truncated four-byte form
            vec![0xE2, 0x28, 0xA1],       // a bad continuation
            vec![0x41, 0xC3, 0xA9, 0x42],
        ];
        for c in cases.iter() {
            let want: Option<Vec<u32>> = match std::str::from_utf8(c) {
                Ok(t) => Some(t.chars().map(|ch| ch as u32).collect()),
                Err(_) => None,
            };
            assert_eq!(utf8_decode(c, 0, c.len()), want, "{:?}", c);
        }
    }

    /// An inductive record, its three member arrays and their optional
    /// redundant fields.
    #[test]
    fn inductive_record() {
        let l = concat!(
            "{\"inductive\":{\"ctors\":[{\"isUnsafe\":false,\"levelParams\":[],",
            "\"name\":2,\"numFields\":1,\"numParams\":0,\"type\":3,\"cidx\":0,",
            "\"induct\":1}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,",
            "\"levelParams\":[],\"name\":4,\"numIndices\":0,\"numMinors\":1,",
            "\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":2,",
            "\"nfields\":1,\"rhs\":5}],\"type\":6}],\"types\":[{\"all\":[1],\"ctors\":[2],",
            "\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,",
            "\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
            "\"numParams\":0,\"type\":7}]}}\n"
        );
        match one(l) {
            LineRec::Decl(DeclRec::Ind(tys, cts, rcs)) => {
                assert_eq!(tys.len(), 1);
                assert_eq!(cts.len(), 1);
                assert_eq!(rcs.len(), 1);
                assert_eq!(cts[0].cidx, Some(0));
                assert_eq!(cts[0].induct, Some(1));
                assert_eq!(rcs[0].rules.len(), 1);
                assert_eq!(rcs[0].rules[0].rhs, 5);
                assert_eq!(tys[0].all, vec![1]);
                assert_eq!(rcs[0].all, vec![1]);
            }
            _ => panic!("not an inductive record"),
        }
    }

    /// An inductive record whose one type record carries `fs` before its
    /// `levelParams` (the feature flags of lean4export 3.2.0).
    fn flag_line(fs: &str) -> String {
        format!(
            "{}{}{}",
            concat!(
                "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],",
                "\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,"
            ),
            fs,
            concat!(
                "\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
                "\"numParams\":0,\"type\":6}]}}\n"
            )
        )
    }

    fn type_rec(line: &str) -> IndTypeRec {
        match one(line) {
            LineRec::Decl(DeclRec::Ind(mut tys, _, _)) => {
                assert_eq!(tys.len(), 1);
                tys.pop().unwrap()
            }
            _ => panic!("not an inductive record"),
        }
    }

    fn flags_of(t: &IndTypeRec) -> Option<[bool; 5]> {
        crate::frontend::export_c::ind_type_rec_flags(t).map(|f| {
            [f.is_impredicative, f.is_k, f.has_projections, f.has_eta, f.has_large_elim]
        })
    }

    /// The feature flags (con-leche's `ScanTests`, task #630): all five in
    /// either key order, none, a partial record, a non-boolean, a repeat.
    #[test]
    fn ind_type_feature_flags() {
        use crate::frontend::export_c::ind_type_rec_flags_partial;
        let t = type_rec(&flag_line(concat!(
            "\"isImpredicative\":true,\"isK\":false,\"hasProjections\":false,",
            "\"hasEta\":false,\"hasLargeElim\":true,"
        )));
        assert_eq!(flags_of(&t), Some([true, false, false, false, true]));
        assert!(!ind_type_rec_flags_partial(&t));
        let t = type_rec(&flag_line(concat!(
            "\"hasLargeElim\":false,\"hasEta\":true,\"hasProjections\":true,",
            "\"isK\":false,\"isImpredicative\":false,"
        )));
        assert_eq!(flags_of(&t), Some([false, false, true, true, false]));
        let t = type_rec(&flag_line(""));
        assert_eq!(flags_of(&t), None);
        assert!(!ind_type_rec_flags_partial(&t));
        let t = type_rec(&flag_line("\"isImpredicative\":true,\"isK\":false,"));
        assert_eq!(flags_of(&t), None);
        assert!(ind_type_rec_flags_partial(&t));
        bad(&flag_line("\"hasEta\":1,"));
        is_tag(&flag_line("\"isK\":true,\"isK\":false,"), ErrTag::DuplicateKey);
    }

    /// An inductive record whose one type record carries `refl` between
    /// `isRec` and `isUnsafe`.
    fn refl_line(refl: &str) -> String {
        format!(
            "{}{}{}",
            concat!(
                "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],",
                "\"ctors\":[2],\"isRec\":true,"
            ),
            refl,
            concat!(
                "\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,",
                "\"numNested\":0,\"numParams\":0,\"type\":6}]}}\n"
            )
        )
    }

    /// `isReflexive` is optional (con-leche's `ScanTests`, task #630): lean4
    /// dropped it from `InductiveVal`.  Read alike with and without it; a
    /// non-boolean or a repeat stays an error.
    #[test]
    fn ind_type_reflexive_optional() {
        let t = type_rec(&refl_line(""));
        assert_eq!(t.ctors, vec![2]);
        assert!(t.is_rec);
        let t = type_rec(&refl_line("\"isReflexive\":true,"));
        assert_eq!(t.ctors, vec![2]);
        assert!(t.is_rec);
        bad(&refl_line("\"isReflexive\":1,"));
        is_tag(
            &refl_line("\"isReflexive\":true,\"isReflexive\":true,"),
            ErrTag::DuplicateKey,
        );
    }

    /// `def` hints: the three spellings, and the `regular 0` default.
    #[test]
    fn def_hints() {
        let with = |h: &str| -> HintsRec {
            let line = format!(
                "{{\"def\":{{\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":2,\"value\":3{}}}}}\n",
                h
            );
            match one(&line) {
                LineRec::Decl(DeclRec::Defn(_, _, h, sf)) => {
                    assert_eq!(s(&sf), "safe");
                    h
                }
                _ => panic!("not a def record"),
            }
        };
        assert!(matches!(with(""), HintsRec::Regular(0)));
        assert!(matches!(with(",\"hints\":\"abbrev\""), HintsRec::Abbrev));
        assert!(matches!(with(",\"hints\":\"opaque\""), HintsRec::Opaque));
        assert!(matches!(
            with(",\"hints\":{\"regular\":5}"),
            HintsRec::Regular(5)
        ));
    }

    /// A `quot` record keeps its `kind` spelling as code points.
    #[test]
    fn quot_kind_is_code_points() {
        let l = "{\"quot\":{\"kind\":\"ctor\",\"levelParams\":[],\"name\":1,\"type\":2}}\n";
        match one(l) {
            LineRec::Decl(DeclRec::Quot(cv, kind)) => {
                assert_eq!(cv.name, 1);
                assert_eq!(s(&kind), "ctor");
            }
            _ => panic!("not a quot record"),
        }
    }

    /// An incomplete tail is `0`, not an error: that is what tells
    /// `feed_chunk` to carry the bytes into the next chunk.
    #[test]
    fn incomplete_tail_is_position_zero() {
        let b = b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Na";
        assert!(scan_line_fwd(b, 0).is_err());
        assert!(!newline_from(b, 0));
        let b2 = b"{\"il\":1,\"succ\":0}";
        match scan_line_fwd(b2, 0) {
            Ok((_, j)) => assert_eq!(j, 0),
            Err(e) => panic!("{}", s(&scan_err_render(&e))),
        }
    }

    /// **A line ends at the first newline, always** (con-leche task #290).
    /// Two scanners used to step over one, and each tightening only ever
    /// refuses more: a raw control byte after a backslash inside a string,
    /// and a newline inside the `meta` header's braced value.
    #[test]
    fn no_scanner_steps_over_a_newline() {
        // `\` + newline is no escape the format has, so the string does not
        // close and the bytes after the newline are not swallowed
        let body = b"a\\\nb\"";
        assert_eq!(str_close(body, 0), 0);
        // a string that closes on the same line still does
        let ok = b"a\\nb\"";
        assert_eq!(str_close(ok, 0), 4);
        // the header's value stops at a newline rather than swallowing the
        // next line into itself
        let hdr = b"{\"x\":\n{\"in\":1}}\n";
        assert_eq!(skip_value(hdr, 0), 0);
        is_tag("{\"meta\":{\"x\":\n{\"in\":1}}", ErrTag::ExpectedObject);
    }

    /// **The line is standard JSON** (con-leche task #641): a key or a fixed
    /// spelling written with escapes reads as its text, `-0` is a number that
    /// denotes zero, and the `meta` header's value must be a JSON value.
    #[test]
    fn json_escapes_and_negative_zero() {
        // an escaped key
        assert!(matches!(
            one("{\"i\\u006e\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n"),
            LineRec::Name(1, NameRec::Str(0, _))
        ));
        // an escaped key that is none of the dialect's
        is_tag(
            "{\"in\":1,\"str\":{\"pre\":0,\"s\\u0074rr\":\"x\"}}\n",
            ErrTag::UnknownKey,
        );
        // an escaped binder info, hint and natVal
        assert!(matches!(
            one("{\"lam\":{\"binderInfo\":\"impl\\u0069cit\",\"body\":2,\"name\":0,\"type\":4},\"ie\":5}\n"),
            LineRec::Expr(5, ExprRec::Lam(0, BinderInfoRec::Implicit, 4, 2))
        ));
        match one("{\"ie\":9,\"natVal\":\"1\\u0032\"}\n") {
            LineRec::Expr(9, ExprRec::NatVal(d)) => assert_eq!(d, b"12".to_vec()),
            _ => panic!("not a natVal"),
        }
        is_tag("{\"ie\":9,\"natVal\":\"1\\u0061\"}\n", ErrTag::BadNatVal);
        // `-0` where an index stands, and in an index list
        assert!(matches!(
            one("{\"ie\":-0,\"bvar\":-0}\n"),
            LineRec::Expr(0, ExprRec::Bvar(0))
        ));
        match one("{\"ie\":3,\"const\":{\"name\":1,\"us\":[-0,2]}}\n") {
            LineRec::Expr(3, ExprRec::Const(1, us)) => assert_eq!(us, vec![0, 2]),
            _ => panic!("not a const"),
        }
        // any other negative number is no index
        is_tag("{\"ie\":-1,\"bvar\":0}\n", ErrTag::ExpectedNat);
        is_tag("{\"ie\":-00,\"bvar\":0}\n", ErrTag::ExpectedNat);
        // the header: any JSON object, integers only
        assert!(matches!(
            one("{\"meta\":{\"a\":[1,-2,true,false,null,\"s\",{}],\"b\":{}}}\n"),
            LineRec::Header
        ));
        is_tag("{\"meta\":{\"v\":2.5}}\n", ErrTag::ExpectedObject);
        is_tag("{\"meta\":{\"v\":[1,]}}\n", ErrTag::ExpectedObject);
        is_tag("{\"meta\":{\"v\":\"\\q\"}}\n", ErrTag::ExpectedObject);
        is_tag("{\"meta\":{\"v\" 1}}\n", ErrTag::ExpectedObject);
    }

    /// The decoded key's lookup is the in-place classifier's on every key of
    /// the alphabet, and refuses a non-ASCII spelling.
    #[test]
    fn key_of_string_is_key_at() {
        for sp in [
            "all", "binderInfo", "i", "ie", "in", "il", "isReflexive", "levelParams", "value",
        ] {
            let cps: Vec<u32> = sp.chars().map(|c| c as u32).collect();
            let q = format!("\"{}\"", sp);
            let b = q.as_bytes();
            assert!(key_beq(&key_of_string(&cps), &key_at(b, 0, sp.len())), "{}", sp);
            assert!(!key_beq(&key_of_string(&cps), &Key::KUnknown), "{}", sp);
        }
        assert!(key_beq(&key_of_string(&[0xe9]), &Key::KUnknown));
        assert!(key_beq(&key_of_string(&[]), &Key::KUnknown));
    }

    /// **The header's value is skipped without recursion** (task #197): a
    /// value nested a million levels deep, on a test thread's 2 MiB stack,
    /// which the one-frame-per-level port overflowed at well under that.
    #[test]
    fn skip_value_deep_nesting() {
        let n = 1_000_000;
        let mut v: Vec<u8> = Vec::new();
        for _ in 0..n {
            v.extend_from_slice(b"[{\"a\":");
        }
        v.push(b'0');
        for _ in 0..n {
            v.extend_from_slice(b"}]");
        }
        assert_eq!(skip_value(&v, 0), v.len());
        // one bracket short: not a value
        v.pop();
        assert_eq!(skip_value(&v, 0), 0);
        let mut line: Vec<u8> = b"{\"meta\":{\"x\":".to_vec();
        line.extend(std::iter::repeat(b'[').take(n));
        line.extend(std::iter::repeat(b']').take(n));
        line.extend_from_slice(b"}}\n");
        assert!(matches!(scan_line_fwd(&line, 0), Ok((LineRec::Header, _))));
    }

    /// The skipper's shapes, one per production of con-leche's seven.
    #[test]
    fn skip_value_shapes() {
        let ok: [&[u8]; 12] = [
            b"0", b"-12", b"null", b"true", b"false", b"\"s\\n\"", b"[]", b"[ ]",
            b"{}", b"[1, [2,{}], {\"a\" : [true]}]", b"{\"a\":1,\"b\":{\"c\":[]}}",
            b"[[[]],[]]",
        ];
        for t in ok.iter() {
            assert_eq!(skip_value(t, 0), t.len(), "{:?}", t);
        }
        let bad: [&[u8]; 12] = [
            b"", b"-", b"nul", b"[", b"[1,]", b"[,1]", b"{\"a\"}", b"{\"a\":}",
            b"{,}", b"{\"a\":1,}", b"[1}", b"{\"a\":1]",
        ];
        for t in bad.iter() {
            assert_eq!(skip_value(t, 0), 0, "{:?}", t);
        }
        // a value followed by more bytes ends where the value ends
        assert_eq!(skip_value(b"[1] x", 0), 3);
        assert_eq!(skip_value(b"x[1]", 1), 4);
    }
}
