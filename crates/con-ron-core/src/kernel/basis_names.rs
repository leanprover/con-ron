//! The pinned basis names — `ConLeche/Kernel/Basis/Names.lean`.
//!
//! Ported here because `Kernel/Core.lean` (task #18) reads every one of
//! them: the `Nat`/`String` literal guards,
//! the `And`-only η rescue and the `reservedBasisNames` exclusions in the
//! structure-η certificate.  The rest of `Kernel/Basis.lean` (the pinned
//! declarations themselves, one module per basis type) is a later task; this
//! file is self-contained and mentions no expression representation, exactly
//! as the Lean's does.
//!
//! **Lean's `def` is a value, Rust's is a function.**  Each cited `def` is a
//! closed top-level `Name`, built once at module initialization by Lean's
//! runtime and marked persistent.  The Aeneas subset has no such thing (task
//! #11's `bvarPool` note: a `static` cannot allocate a `P` tree and the
//! lazy alternatives are outside DESIGN.md §3.4), so each name is a
//! *function* that rebuilds its `Name` — the same value, at the cost of one
//! `P` allocation per call.  The interned checker looks names up through
//! `FEnv`'s index, so no comparison sees the difference; the saving can come
//! back in P1.6 as a pinned-name table in `CState` without touching the
//! model, because the model is the built name either way.
//!
//! String literals are `Vec<u32>` code points (DESIGN.md §3.3), spelled as a
//! `const […]` inside the function that needs it and copied by
//! `core_types::code_points`.

use crate::kernel::core_types;
use crate::kernel::name;
use crate::kernel::name::Name;
use std::vec::Vec;

/// con-leche: ConLeche/Kernel/Basis/Names.lean:17-18 eqName
/// The name of the basis equality type.
pub fn eq_name() -> Name {
    const S: [u32; 2] = [69, 113];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:20-21 eqReflName
/// The name of the basis equality constructor.
pub fn eq_refl_name() -> Name {
    const S: [u32; 4] = [114, 101, 102, 108];
    name::mk_str(eq_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames
/// `n.str "rec"`, the recursor-name suffix four of the reserved names share
/// (`eqName.str "rec"`, `natName.str "rec"`, …).  A named helper because
/// Rust has no string literals in the core; the Lean spells the suffix out
/// at each of the four sites.
pub fn rec_of(n: Name) -> Name {
    const S: [u32; 3] = [114, 101, 99];
    name::mk_str(n, core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:23-24 natName
/// The name `Nat`.
pub fn nat_name() -> Name {
    const S: [u32; 3] = [78, 97, 116];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:26-27 natZeroName
/// The name `Nat.zero`.
pub fn nat_zero_name() -> Name {
    const S: [u32; 4] = [122, 101, 114, 111];
    name::mk_str(nat_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:29-30 natSuccName
/// The name `Nat.succ`.
pub fn nat_succ_name() -> Name {
    const S: [u32; 4] = [115, 117, 99, 99];
    name::mk_str(nat_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:32 emptyName
/// The name `Empty`.
pub fn empty_name() -> Name {
    const S: [u32; 5] = [69, 109, 112, 116, 121];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:34-38 falseName
/// The name of the pinned `False` basis type.
pub fn false_name() -> Name {
    const S: [u32; 5] = [70, 97, 108, 115, 101];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:40-41 quotName
/// The name of the basis quotient type.
pub fn quot_name() -> Name {
    const S: [u32; 4] = [81, 117, 111, 116];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:43-44 quotMkName
/// The name of the basis quotient constructor.
pub fn quot_mk_name() -> Name {
    const S: [u32; 2] = [109, 107];
    name::mk_str(quot_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:46-47 quotLiftName
/// The name of the basis quotient lift eliminator.
pub fn quot_lift_name() -> Name {
    const S: [u32; 4] = [108, 105, 102, 116];
    name::mk_str(quot_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:49-50 quotIndName
/// The name of the basis quotient induction eliminator.
pub fn quot_ind_name() -> Name {
    const S: [u32; 3] = [105, 110, 100];
    name::mk_str(quot_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:52-53 quotSoundName
/// The name of the basis quotient soundness axiom.
pub fn quot_sound_name() -> Name {
    const S: [u32; 5] = [115, 111, 117, 110, 100];
    name::mk_str(quot_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:62-63 stringName
/// The name `String`.
pub fn string_name() -> Name {
    const S: [u32; 6] = [83, 116, 114, 105, 110, 103];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:65-67 stringOfByteArrayName
/// The name `String.ofByteArray`, `String`'s constructor.
pub fn string_of_byte_array_name() -> Name {
    const S: [u32; 11] = [111, 102, 66, 121, 116, 101, 65, 114, 114, 97, 121];
    name::mk_str(string_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:69-70 listName
/// The name `List`.
pub fn list_name() -> Name {
    const S: [u32; 4] = [76, 105, 115, 116];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:72-74 listUtf8EncodeName
/// The name `List.utf8Encode` (the string certificates' variant pin).
pub fn list_utf8_encode_name() -> Name {
    const S: [u32; 10] = [117, 116, 102, 56, 69, 110, 99, 111, 100, 101];
    name::mk_str(list_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:82-83 stringOfListName
/// The name `String.ofList`.
pub fn string_of_list_name() -> Name {
    const S: [u32; 6] = [111, 102, 76, 105, 115, 116];
    name::mk_str(string_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:85-86 charName
/// The name `Char`.
pub fn char_name() -> Name {
    const S: [u32; 4] = [67, 104, 97, 114];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:88-89 charOfNatName
/// The name `Char.ofNat`.
pub fn char_of_nat_name() -> Name {
    const S: [u32; 5] = [111, 102, 78, 97, 116];
    name::mk_str(char_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:91-92 listNilName
/// The name `List.nil`.
pub fn list_nil_name() -> Name {
    const S: [u32; 3] = [110, 105, 108];
    name::mk_str(list_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:94-95 listConsName
/// The name `List.cons`.
pub fn list_cons_name() -> Name {
    const S: [u32; 4] = [99, 111, 110, 115];
    name::mk_str(list_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:97-107 andName
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove basis_names::and_name_refines, then delete this line
/// The name `And`: the one propositional structure whose recursor is rescued
/// on a stuck proof (`core_k::major_to_ctor`'s `And` branch).
pub fn and_name() -> Name {
    const S: [u32; 3] = [65, 110, 100];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:102-103 byteArrayName
/// The name `ByteArray`.
pub fn byte_array_name() -> Name {
    const S: [u32; 9] = [66, 121, 116, 101, 65, 114, 114, 97, 121];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:105-107 byteArrayIsValidUTF8Name
/// The name `ByteArray.IsValidUTF8`.
pub fn byte_array_is_valid_utf8_name() -> Name {
    const S: [u32; 11] = [73, 115, 86, 97, 108, 105, 100, 85, 84, 70, 56];
    name::mk_str(byte_array_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:109-110 byteArrayMkName
/// The name `ByteArray.mk`.
pub fn byte_array_mk_name() -> Name {
    const S: [u32; 2] = [109, 107];
    name::mk_str(byte_array_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:112-113 arrayName
/// The name `Array`.
pub fn array_name() -> Name {
    const S: [u32; 5] = [65, 114, 114, 97, 121];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:115-116 arrayMkName
/// The name `Array.mk`.
pub fn array_mk_name() -> Name {
    const S: [u32; 2] = [109, 107];
    name::mk_str(array_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:118-119 uint8Name
/// The name `UInt8`.
pub fn uint8_name() -> Name {
    const S: [u32; 5] = [85, 73, 110, 116, 56];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:121-122 uint8OfNatName
/// The name `UInt8.ofNat`.
pub fn uint8_of_nat_name() -> Name {
    const S: [u32; 5] = [111, 102, 78, 97, 116];
    name::mk_str(uint8_name(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:124-125 bitVecName
/// The name `BitVec` (the field type of `UInt8`).
pub fn bit_vec_name() -> Name {
    const S: [u32; 6] = [66, 105, 116, 86, 101, 99];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:127-128 finName
/// The name `Fin` (the field type of `BitVec`).
pub fn fin_name() -> Name {
    const S: [u32; 3] = [70, 105, 110];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:130-131 uint32Name
/// The name `UInt32` (the field type of `Char`).
pub fn uint32_name() -> Name {
    const S: [u32; 6] = [85, 73, 110, 116, 51, 50];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames
/// Names reserved for the pinned basis blocks; no other declaration may use
/// them.  The cited `List Name` is a `Vec<Name>` built in the cited order,
/// and the four `… .str "rec"` entries go through `rec_of`.  `PSigma'` is not
/// among them (con-leche's task #175 W6).
pub fn reserved_basis_names() -> Vec<Name> {
    let mut ns: Vec<Name> = Vec::new();
    ns.push(eq_name());
    ns.push(eq_refl_name());
    ns.push(rec_of(eq_name()));
    ns.push(nat_name());
    ns.push(nat_zero_name());
    ns.push(nat_succ_name());
    ns.push(rec_of(nat_name()));
    ns.push(empty_name());
    ns.push(rec_of(empty_name()));
    ns.push(false_name());
    ns.push(rec_of(false_name()));
    ns.push(quot_name());
    ns.push(quot_mk_name());
    ns.push(quot_lift_name());
    ns.push(quot_ind_name());
    ns.push(quot_sound_name());
    ns
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:155-156 sorryAxName
/// The name `sorryAx` — the one axiom the checker tolerates as a
/// *declaration* (its record installs nothing), which makes any *use* of it a
/// positively detected unsupported feature: the decline is decided where the
/// constant fails to resolve, in `core_k::unknown_const_error` and
/// `checker_base::unresolved_consts_error`.
pub fn sorry_ax_name() -> Name {
    const S: [u32; 7] = [115, 111, 114, 114, 121, 65, 120];
    name::mk_str(name::anonymous(), core_types::code_points(&S))
}

#[cfg(test)]
mod tests {
    use crate::kernel::basis_names as bn;
    use crate::kernel::name;

    /// Every reserved name is distinct, and the list is the cited 16.
    #[test]
    fn reserved_names_are_sixteen_and_distinct() {
        let ns = bn::reserved_basis_names();
        assert_eq!(ns.len(), 16);
        for i in 0..ns.len() {
            for j in 0..ns.len() {
                assert_eq!(name::beq(&ns[i], &ns[j]), i == j, "{i} vs {j}");
            }
        }
    }

    /// The shapes the checker's pins rely on: prefix, suffix and the `rec_of`
    /// helper agreeing with the spelled-out names.
    #[test]
    fn name_shapes() {
        assert!(name::beq(&bn::reserved_basis_names()[2], &bn::rec_of(bn::eq_name())));
        assert!(name::beq(
            &bn::nat_zero_name(),
            &bn::reserved_basis_names()[4]
        ));
        // distinct heads
        assert!(!name::beq(&bn::nat_name(), &bn::string_name()));
        assert!(!name::beq(&bn::and_name(), &bn::nat_name()));
        // `Name.beq` is structural, so a rebuilt name equals the first build
        assert!(name::beq(&bn::char_of_nat_name(), &bn::char_of_nat_name()));
    }
}
