//! `ConLeche/Frontend/Scan/Fast.lean` — the byte recogniser for the
//! lean4export dialect.  The stream arrives as byte chunks and is read here
//! directly: no line `String`, no JSON DOM, no key lookups.  `scan_line_fwd`
//! decodes one line into a `scan_types::LineRec` and reports where the next
//! line begins; `export_c::apply_line` applies the record.
//!
//! **`Scan/Naive.lean` is the specification.**  con-leche has two recognisers
//! — the naive reference one over `List UInt8` and this byte scanner — and a
//! kernel-checked equality between them (`Scan/Equiv*.lean`, `@[csimp]`).
//! There is ONE Rust recogniser, so every item below cites the `Naive`
//! declaration that *specifies* it beside the `Fast` one it ports.  Where the
//! two disagree in shape, the Rust follows whichever is the honest
//! description of the Rust: see deviations 2 and 3.
//!
//! **Six standing deviations.**
//!
//! 1. **Recursion becomes `loop`.**  Every `scan*Loop` of `Fast.lean` is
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
//!    `Fast.lean` classifies a key by its first byte and its length and then
//!    compares the rest with an UNROLLED chain of byte literals
//!    (`lit1`…`lit10`, task #264) because a Lean string literal in that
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
//! 3. **The slot loop is factored out once** (`next_member`), as
//!    `naiveObjLoop` factors it in the specification, instead of being
//!    written out per object as `Fast.lean` does.  Each `scan_*_loop` is
//!    still its own function with its own `seen` bits and its own required
//!    mask, so it lines up with its Lean twin key for key.
//! 4. **Numbers are `u64`** and a `natVal` literal keeps its digits
//!    (`scan_types`' module note): `readNat`/`readNat64`/`readNatAt` collapse
//!    into one `read_nat_at` that fails with `ErrTag::IndexOverflow` rather
//!    than growing into a bignum, and `scan_quoted_nat` returns the digit
//!    BYTES.
//! 5. **The port carries its own UTF-8 decoder** (task #84).  con-leche's
//!    `String.fromUTF8?` is a Lean `String` primitive; the core's `String` is
//!    a `Vec<u32>` of code points (DESIGN.md §3.3) and `str::from_utf8` is
//!    outside the subset, so `utf8_decode_onto` spells the conversion out
//!    (onto an accumulator, which is `unescape_go`'s `acc ++ s`).  It and its
//!    `utf8_decode` wrapper are the only new items of this module beyond the
//!    ones §3.4 forces.  (The encoder `utf8_of` went with con-leche's task
//!    #639: the decoder now appends code points, never bytes.)
//! 6. **The four `[{…}, …]` list loops stay four functions.**  The unverified
//!    twin shares them through a closure argument; a higher-order argument is
//!    outside the subset, and `Fast.lean` writes the four out separately in
//!    any case, so each Lean loop keeps its own Rust function.

use crate::frontend::scan_types::{
    key_beq, CVRec, DeclRec, ErrTag, ExprRec, HintsRec, IndCtorRec, IndRecRec, IndTypeRec, Key,
    LevelRec, LineRec, NameRec, RuleRec, ScanErr, ScanRes,
};

/// con-leche: none — `ScanErr.mk` at a byte offset; con-leche writes the
/// anonymous-constructor literal `⟨i.toNat, .tag⟩` inline at every failure
/// site of `Scan/Fast.lean`.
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:155-165 matchLit
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:94-96 naiveLit
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::match_lit_refines, then delete this line
/// con-leche: ConLeche/Verify/Scan/Kit.lean:98-99 lit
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:167-183 keyEnd
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::key_end_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:264-273 naiveKeyBody
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::key_end_refines, then delete this line
/// The position of the closing quote of the key whose *contents* start at `j`;
/// `0` when there is none within the line (a key never carries an escape or a
/// control byte).
pub fn key_end(b: &[u8], j: usize) -> usize {
    let mut j = j;
    while j < b.len() {
        let c = b[j];
        if c == 34 {
            return j;
        }
        if c < 32 || c == 92 {
            return 0;
        }
        j += 1;
    }
    0
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:284-519 keyAt
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:197-199 lit1
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:201-203 lit2
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:205-208 lit3
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:210-214 lit4
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:216-220 lit5
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:222-227 lit6
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:229-234 lit7
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:236-242 lit8
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:244-250 lit9
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:252-259 lit10
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:261-266 lit11
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:268-274 lit13
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:276-282 lit14
/// con-leche: ConLeche/Frontend/Scan/Records.lean:346-368 keyTable
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::key_at_refines, then delete this line
/// con-leche: ConLeche/Verify/Scan/KeyTable.lean:25-30 keyOf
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:521-526 valueAt
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:304-309 naiveValue
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::value_at_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:536-540 scanBool
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:98-105 naiveBool
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_bool_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:576-583 numEnd
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::num_end_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:80-85 naiveNum
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::num_end_refines, then delete this line
/// The position after a JSON *number* at `i`, or `i` when there is none.  A
/// digit run, with JSON's own leading-zero rule: `0` stands alone, and no
/// other number starts with one.
pub fn num_end(b: &[u8], i: usize) -> usize {
    let e = skip_digits(b, i);
    if e == i {
        i
    } else if byte_at(b, i) == 48 && e != i + 1 {
        i
    } else {
        e
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:585-593 readNatAt
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::read_nat_at_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:542-554 readNat64
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:114-123 readNat
/// con-leche: ConLeche/Verify/Frontend/Digits.lean:33-35 digitsVal
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::read_nat_at_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:87-92 naiveNat
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::read_nat_at_refines, then delete this line
/// The value of the decimal digit run `[i, e)`.  con-leche accumulates in a
/// machine word while the run is at most 18 digits and in `Nat` otherwise;
/// here the run is a `u64` and anything longer is `IndexOverflow` (deviation
/// 4 of the module note).  Only a `natVal` literal is unbounded, and it does
/// not come through here — `scan_quoted_nat` keeps its digits.
pub fn read_nat_at(b: &[u8], i: usize, e: usize) -> Result<u64, ScanErr> {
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:125-146 strClose
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:107-125 naiveStrBody
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::str_close_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:595-604 hasEscape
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-612 hexVal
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:614-625 escChar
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:627-633 hex4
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:635-643 runEnd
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:645-694 unescapeGo
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:135-186 naiveUnescape
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::unescape_go_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:696-716 scanString
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:220-232 naiveStr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_string_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:725-738 scanQuotedNat
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_quoted_nat_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:234-242 naiveQuotedNat
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_quoted_nat_refines, then delete this line
/// A quoted decimal (`"natVal":"12"`).  Deviation 4 of the module note: the
/// digits, not their value — this is the dialect's one unbounded number and
/// `export_c` turns it into a `ron::Nat`.  The digits are ASCII by
/// construction (`skip_digits` accepted them), so the literal's BYTES are its
/// text and no decoding is needed.
pub fn scan_quoted_nat(b: &[u8], i: usize) -> ScanRes<Vec<u8>> {
    if byte_at(b, i) != 34 {
        return err(i, ErrTag::BadNatVal);
    }
    let e = skip_digits(b, i + 1);
    if e == i + 1 || byte_at(b, e) != 34 {
        return err(i, ErrTag::BadNatVal);
    }
    Ok((b[i + 1..e].to_vec(), e + 1))
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:748-762 scanBinderInfo
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_binder_info_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:244-260 naiveBinderInfo
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_binder_info_refines, then delete this line
/// The four `binderInfo` spellings, validated and dropped (task #142): kernel
/// typing erases binder annotations, and an unknown spelling is a malformed
/// record rather than a silently ignored one.  `0` is the failure.
pub fn scan_binder_info(b: &[u8], i: usize) -> usize {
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
        0
    } else if match_lit(b, i + 1, &S_DEFAULT) {
        i + 9
    } else if match_lit(b, i + 1, &S_IMPLICIT) {
        i + 10
    } else if match_lit(b, i + 1, &S_STRICT) {
        i + 16
    } else if match_lit(b, i + 1, &S_INST) {
        i + 14
    } else {
        0
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:778-806 scanNatListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_nat_list_loop_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:313-336 naiveListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_nat_list_loop_refines, then delete this line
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
        } else if is_digit(c) {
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:808-810 scanNatList
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:338-343 naiveList
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_nat_list_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:345-346 naiveNatList
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_nat_list_refines, then delete this line
pub fn scan_nat_list(b: &[u8], i: usize) -> ScanRes<Vec<u64>> {
    if byte_at(b, i) == 91 {
        scan_nat_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:820-851 scanHints
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_hints_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:350-379 naiveHints
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_hints_refines, then delete this line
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
            err(i, ErrTag::BadHints)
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
        match key_at(b, p, ke - (p + 1)) {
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

/// con-leche: ConLeche/Frontend/Scan/Fast.lean:776-800 skipBraced
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::skip_braced_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:387-407 naiveSkipBraced
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::skip_braced_refines, then delete this line
/// Skip a `{`/`[`-opened value whose opening bracket is at `i - 1`, counting
/// brackets and stepping over strings; `0` when it does not close, **or when
/// a newline comes first**.  The `meta` header is validated *loosely* — its
/// value must be a bracket- and string-balanced JSON value — and skipped.
///
/// The newline arm is con-leche task #290: the header is one line like every
/// other record, and without it a header cut by a newline swallowed the
/// following lines into itself.
pub fn skip_braced(b: &[u8], i: usize, depth: u64) -> usize {
    let mut i = i;
    let mut depth = depth;
    while i < b.len() {
        let c = b[i];
        if c == 34 {
            let e = str_close(b, i + 1);
            if e == 0 {
                return 0;
            }
            i = e + 1;
        } else if c == 10 {
            return 0;
        } else if c == 123 || c == 91 {
            i += 1;
            depth += 1;
        } else if c == 125 || c == 93 {
            if depth == 0 {
                return i + 1;
            }
            i += 1;
            depth -= 1;
        } else {
            i += 1;
        }
    }
    0
}

// ---------------------------------------------------------------------------
// The objects
// ---------------------------------------------------------------------------

/// con-leche: none — one step of the slot loop every `scan*Loop` of
/// `Scan/Fast.lean` writes out inline, factored once as
/// `Scan/Naive.lean`'s `naiveObjLoop` factors it (module note, deviation 3).
pub enum Member {
    /// the closing brace, `i` on it
    Close,
    /// a key: its classification, the position of its opening quote (the
    /// `noProgress` guard's `i`), and the position of its value
    Key(Key, usize, usize),
}

/// con-leche: ConLeche/Frontend/Scan/Naive.lean:429-466 naiveObjLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::next_member_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:411-415 Slot
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::next_member_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:417-422 Slot.of
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::next_member_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:424-427 Slot.drop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::next_member_refines, then delete this line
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
                Member::Key(key_at(b, i, ke - (i + 1)), i, v),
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
/// of `Scan/Fast.lean` opens with (`if (seen &&& bit) != 0 then .err
/// ⟨i.toNat, .duplicateKey⟩`).
pub fn dup(seen: u32, bit: u32) -> bool {
    seen & bit != 0
}

/// con-leche: none — the `noProgress` guard every slot of every `scan*Loop`
/// of `Scan/Fast.lean` closes with (`if _hj : i < e then … else .err
/// ⟨i.toNat, .noProgress⟩`).  Unreachable — a scanner consumes at least the
/// byte it dispatched on — and it is what makes the Rust loops terminate.
pub fn prog(ks: usize, e: usize) -> bool {
    ks < e
}

/// con-leche: none — the `numEnd`/`readNatAt`/`noProgress` chain every
/// `Nat`-valued slot of every `scan*Loop` of `Scan/Fast.lean` writes out.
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:988-1036 scanStrNameLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_str_name_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1038-1042 scanStrName
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:484-485 naiveStrName
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_str_name_refines, then delete this line
/// `{"pre":p,"str":s}` — a name-table entry's string payload.
pub fn scan_str_name(b: &[u8], i: usize) -> ScanRes<NameRec> {
    if byte_at(b, i) == 123 {
        scan_str_name_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1044-1091 scanNumNameLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_num_name_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1093-1097 scanNumName
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:493-494 naiveNumName
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_num_name_refines, then delete this line
/// `{"i":n,"pre":p}` — a name-table entry's numeric payload.
pub fn scan_num_name(b: &[u8], i: usize) -> ScanRes<NameRec> {
    if byte_at(b, i) == 123 {
        scan_num_name_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1099-1146 scanAppExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_app_expr_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1148-1152 scanAppExpr
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:504-505 naiveAppExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_app_expr_refines, then delete this line
/// `{"arg":A,"fn":F}` — 80 % of every stream's lines.
pub fn scan_app_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_app_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1154-1220 scanLamExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_binder_expr_loop_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1228-1294 scanForallExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_binder_expr_loop_refines, then delete this line
/// The two binder loops are one function here: `Fast.lean`'s two copies
/// differ only in the constructor they return, and `Scan/Naive.lean` already
/// shares them (`binderFields`, one field table for both).  `lam` selects the
/// constructor.
pub fn scan_binder_expr_loop(b: &[u8], i: usize, lam: bool) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut bd: u64 = 0;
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
                        ExprRec::Lam(ty, bd)
                    } else {
                        ExprRec::ForallE(ty, bd)
                    },
                    i + 1,
                ));
            }
            Member::Key(k, ks, v) => match k {
                Key::KBinderInfo => {
                    if dup(seen, 1) {
                        return err(ks, ErrTag::DuplicateKey);
                    }
                    let e = scan_binder_info(b, v);
                    if e == 0 {
                        return err(v, ErrTag::BadBinderInfo);
                    }
                    if !prog(ks, e) {
                        return err(ks, ErrTag::NoProgress);
                    }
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
                    let (_x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1222-1226 scanLamExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_lam_expr_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:516-517 naiveLamExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_lam_expr_refines, then delete this line
/// A `lam` binder.  `binderInfo` and `name` are validated and dropped (tasks
/// #142, #203).
pub fn scan_lam_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_binder_expr_loop(b, i + 1, true)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1296-1300 scanForallExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_forall_expr_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:519-520 naiveForallExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_forall_expr_refines, then delete this line
/// A `forallE` binder; as `lam`.
pub fn scan_forall_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_binder_expr_loop(b, i + 1, false)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1302-1377 scanLetExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_let_expr_loop_refines, then delete this line
pub fn scan_let_expr_loop(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    let mut i = i;
    let mut want_member = true;
    let mut seen: u32 = 0;
    let mut bd: u64 = 0;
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
                return Ok((ExprRec::LetE(ty, vl, bd), i + 1));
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
                    let (_x, e) = match slot_nat(b, ks, v) {
                        Err(er) => return Err(er),
                        Ok(p) => p,
                    };
                    seen |= 2;
                    i = e;
                    want_member = false;
                }
                Key::KNondep => {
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1379-1383 scanLetExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_let_expr_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:532-533 naiveLetExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_let_expr_refines, then delete this line
/// A `letE` binder.  `nondep` is the format's field and is not read.
pub fn scan_let_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_let_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1385-1433 scanConstExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_const_expr_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1435-1439 scanConstExpr
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:541-542 naiveConstExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_const_expr_refines, then delete this line
/// `{"name":N,"us":[…]}`.
pub fn scan_const_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_const_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1441-1497 scanProjExprLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_proj_expr_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1499-1503 scanProjExpr
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:551-552 naiveProjExpr
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_proj_expr_refines, then delete this line
/// `{"idx":i,"struct":S,"typeName":T}`.
pub fn scan_proj_expr(b: &[u8], i: usize) -> ScanRes<ExprRec> {
    if byte_at(b, i) == 123 {
        scan_proj_expr_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1505-1561 scanRuleLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_rule_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1563-1567 scanRule
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:562-563 naiveRule
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_rule_refines, then delete this line
/// One recursor rule of an inductive record.
pub fn scan_rule(b: &[u8], i: usize) -> ScanRes<RuleRec> {
    if byte_at(b, i) == 123 {
        scan_rule_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1569-1595 scanRuleListLoop
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:313-336 naiveListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_rule_list_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1597-1601 scanRules
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:565 naiveRules
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_rules_refines, then delete this line
/// The `[…]` of Rule records.
pub fn scan_rules(b: &[u8], i: usize) -> ScanRes<Vec<RuleRec>> {
    if byte_at(b, i) == 91 {
        scan_rule_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1603-1736 scanIndRecLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_rec_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1738-1742 scanIndRec
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:583-584 naiveIndRec
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_rec_refines, then delete this line
/// One member of an inductive record's `recs`.
pub fn scan_ind_rec(b: &[u8], i: usize) -> ScanRes<IndRecRec> {
    if byte_at(b, i) == 123 {
        scan_ind_rec_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1744-1770 scanIndRecListLoop
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:313-336 naiveListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_rec_list_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1772-1776 scanIndRecs
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:586 naiveIndRecs
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_recs_refines, then delete this line
/// The `[…]` of IndRec records.
pub fn scan_ind_recs(b: &[u8], i: usize) -> ScanRes<Vec<IndRecRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_rec_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1778-1957 scanIndTypeLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_type_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1959-1964 scanIndType
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:609-613 naiveIndType
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_type_refines, then delete this line
/// One member of an inductive record's `types`.
pub fn scan_ind_type(b: &[u8], i: usize) -> ScanRes<IndTypeRec> {
    if byte_at(b, i) == 123 {
        scan_ind_type_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1966-1992 scanIndTypeListLoop
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:313-336 naiveListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_type_list_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:1994-1998 scanIndTypes
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:615 naiveIndTypes
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_types_refines, then delete this line
/// The `[…]` of IndType records.
pub fn scan_ind_types(b: &[u8], i: usize) -> ScanRes<Vec<IndTypeRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_type_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2000-2105 scanIndCtorLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_ctor_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2107-2113 scanIndCtor
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:631-632 naiveIndCtor
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_ctor_refines, then delete this line
/// One member of an inductive record's `ctors`.  `cidx` and `induct` are the
/// format's redundant fields and are optional in the dialect.
pub fn scan_ind_ctor(b: &[u8], i: usize) -> ScanRes<IndCtorRec> {
    if byte_at(b, i) == 123 {
        scan_ind_ctor_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2115-2141 scanIndCtorListLoop
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:313-336 naiveListLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_ctor_list_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2143-2147 scanIndCtors
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:634 naiveIndCtors
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_ctors_refines, then delete this line
/// The `[…]` of IndCtor records.
pub fn scan_ind_ctors(b: &[u8], i: usize) -> ScanRes<Vec<IndCtorRec>> {
    if byte_at(b, i) == 91 {
        scan_ind_ctor_list_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedList)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2149-2216 scanAxiomDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_axiom_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2218-2222 scanAxiomDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:664-665 naiveAxiomDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_axiom_decl_refines, then delete this line
/// An `axiom` record.
pub fn scan_axiom_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_axiom_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2224-2319 scanDefDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_def_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2321-2327 scanDefDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:675-676 naiveDefDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_def_decl_refines, then delete this line
/// A `def` record.  A missing `hints` field is `regular 0` — hints steer only
/// the unfolding order of lazy delta, so any default is behaviourally safe.
pub fn scan_def_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_def_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2329-2404 scanThmDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_thm_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2406-2410 scanThmDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:683-684 naiveThmDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_thm_decl_refines, then delete this line
/// A `thm` record.
pub fn scan_thm_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_thm_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2412-2497 scanOpaqueDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_opaque_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2499-2503 scanOpaqueDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:692-693 naiveOpaqueDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_opaque_decl_refines, then delete this line
/// An `opaque` record.
pub fn scan_opaque_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_opaque_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2505-2572 scanQuotDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_quot_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2574-2578 scanQuotDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:703-704 naiveQuotDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_quot_decl_refines, then delete this line
/// A `quot` record.
pub fn scan_quot_decl(b: &[u8], i: usize) -> ScanRes<DeclRec> {
    if byte_at(b, i) == 123 {
        scan_quot_decl_loop(b, i + 1)
    } else {
        err(i, ErrTag::ExpectedObject)
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2580-2657 scanIndDeclLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_decl_loop_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2659-2663 scanIndDecl
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:716-717 naiveIndDecl
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_ind_decl_refines, then delete this line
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2676-2683 LinePayload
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2685-2687 LinePayload.isAbsent
pub fn line_payload_is_absent(p: &LinePayload) -> bool {
    match p {
        LinePayload::Absent => true,
        _ => false,
    }
}

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2689-2836 scanLineLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_line_loop_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:731-870 naiveLineLoop
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_line_loop_refines, then delete this line
/// con-leche: ConLeche/Verify/Scan/Schema.lean:382-386 IdxKey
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
                    let e = skip_braced(b, v + 1, 0);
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2838-2859 scanLineFwd
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_line_fwd_refines, then delete this line
/// con-leche: ConLeche/Frontend/Scan/Naive.lean:872-889 naiveLine
/// con-leche: CHANGED since afdc393f — re-port, re-test, re-prove scan_fast::scan_line_fwd_refines, then delete this line
/// One line of the stream from `i`: the record, and **the position after its
/// newline** — or `0` when the buffer ran out before a newline did, which
/// tells the driver that these bytes are an incomplete tail to carry into the
/// next chunk rather than a line (a continue position is never `0`: it is at
/// least one past the newline).  A line of whitespace is `Blank`; anything
/// between the record's closing brace and the newline is an error.
pub fn scan_line_fwd(b: &[u8], i: usize) -> ScanRes<LineRec> {
    let s = skip_ws(b, i);
    if byte_at(b, s) == 10 {
        return Ok((LineRec::Blank, s + 1));
    }
    if b.len() <= s {
        return Ok((LineRec::Blank, 0));
    }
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

/// con-leche: ConLeche/Frontend/Scan/Scanner.lean:2861-2870 newlineFrom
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
    use crate::frontend::scan_types::scan_err_render;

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
            s(&crate::frontend::scan_types::err_tag_describe(&got)),
            s(&crate::frontend::scan_types::err_tag_describe(&t))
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
            let c = crate::frontend::scan_types::key_code(&k);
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
        assert!(matches!(one("   \n"), LineRec::Blank));
    }

    /// A `natVal` literal keeps its digit BYTES (task #84's change to
    /// `scan_types`: the one unbounded number of the dialect).
    #[test]
    fn nat_val_keeps_its_digits() {
        match one("{\"ie\":9,\"natVal\":\"123456789012345678901234\"}\n") {
            LineRec::Expr(_, ExprRec::NatVal(d)) => {
                assert_eq!(d, b"123456789012345678901234".to_vec());
            }
            _ => panic!("not a natVal"),
        }
    }

    /// A binder line: `binderInfo` and `name` are required and dropped; a
    /// `pw` field (task #119: the binder datum is gone) is an unknown key.
    #[test]
    fn binder_lines() {
        assert!(matches!(
            one("{\"forallE\":{\"binderInfo\":\"instImplicit\",\"body\":2,\"name\":3,\"type\":4},\"ie\":5}\n"),
            LineRec::Expr(5, ExprRec::ForallE(4, 2))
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
        // the header's braced value stops at a newline rather than
        // swallowing the next line into itself
        let hdr = b"{\"x\":\n{\"in\":1}}\n";
        assert_eq!(skip_braced(hdr, 1, 0), 0);
        is_tag("{\"meta\":{\"x\":\n{\"in\":1}}", ErrTag::ExpectedObject);
    }
}
