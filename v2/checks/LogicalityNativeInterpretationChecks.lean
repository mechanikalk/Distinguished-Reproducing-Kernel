import Drk.Papers.Logicality

/-! Derived native sentence fragment, effective codes, normalization certificates,
full-state representation and substitution. These do not assert arithmetic
representability or an internal self-authority/Godel theorem. -/

#print axioms Drk.Logicality.NativeEquations.coefficient_eq_zero_of_bound
#print axioms Drk.Logicality.NativeEquations.check_iff_coefficients
#print axioms Drk.Logicality.NativeEquations.normal_apply
#print axioms Drk.Logicality.NativeEquations.holds_iff_residual_zero
#print axioms Drk.Logicality.NativeEquations.denote_normal
#print axioms Drk.Logicality.NativeEquations.originSection_apply
#print axioms Drk.Logicality.NativeEquations.separatingState_admissible
#print axioms Drk.Logicality.NativeEquations.separatingState_reproduces
#print axioms Drk.Logicality.NativeEquations.denote_separatingState
#print axioms Drk.Logicality.NativeEquations.check_iff_valid
#print axioms Drk.Logicality.NativeEquations.sectionMap_injective
#print axioms Drk.Logicality.NativeEquations.denote_successor
#print axioms Drk.Logicality.NativeEquations.holds_successor_iff
#print axioms Drk.Logicality.NativeEquations.residual_successor
#print axioms Drk.Logicality.NativeEquations.holds_orbit_iff
#print axioms Drk.Logicality.NativeEquations.decode_encodeTerm
#print axioms Drk.Logicality.NativeEquations.encodeTerm_injective
#print axioms Drk.Logicality.NativeEquations.decode_encodeSentence
#print axioms Drk.Logicality.NativeEquations.encodeSentence_injective
#print axioms Drk.Logicality.NativeEquations.checkCode_encodeSentence
#print axioms Drk.Logicality.NativeEquations.checkCode_iff_valid
#print axioms Drk.Logicality.NativeEquations.erase_pack
#print axioms Drk.Logicality.NativeEquations.pack_admissible_iff
#print axioms Drk.Logicality.NativeEquations.pack_code
#print axioms Drk.Logicality.NativeEquations.pack_injective
#print axioms Drk.Logicality.NativeEquations.sectionMap_origin
#print axioms Drk.Logicality.NativeEquations.successor_pack
#print axioms Drk.Logicality.NativeEquations.pack_event_iff
#print axioms Drk.Logicality.NativeEquations.orbit_pack
#print axioms Drk.Logicality.NativeEquations.stored_truth_iff
#print axioms Drk.Logicality.NativeEquations.checkCode_iff_stored_truth
#print axioms Drk.Logicality.NativeEquations.orbit_code
#print axioms Drk.Logicality.NativeEquations.orbit_stored_truth_iff
#print axioms Drk.Logicality.NativeEquations.substituteCode_encode
#print axioms Drk.Logicality.NativeEquations.instantiate_admissible_iff
#print axioms Drk.Logicality.NativeEquations.denote_substitute
#print axioms Drk.Logicality.NativeEquations.holds_substitute
#print axioms Drk.Logicality.NativeEquations.successor_instantiate
#print axioms Drk.Logicality.NativeEquations.check_substitute
#print axioms Drk.Logicality.NativeEquations.checkCode_substitute

open Drk.Logicality.NativeEquations

-- The checker and decoder execute without a semantic oracle. Use kernel
-- reduction, not native_decide, so the audit does not trust external evaluation.
example : checkCode (encodeSentence (.add (.var 0) (.neg (.var 0)), .zero)) = true := by
  rw [checkCode_encodeSentence]
  decide
example : decodeTerm 4 = none := by rw [decodeTerm]; decide
example : checkCode (Nat.pair 4 0) = false := by
  simp only [checkCode, decodeSentence, Nat.unpair_pair]
  rw [decodeTerm]
  decide
example : substituteCode 0 (encodeSentence (.var 0, .var 0)) (encodeTerm (.neg (.var 1))) =
    some (encodeSentence (.neg (.var 1), .neg (.var 1))) := by
  rw [substituteCode_encode]
  rfl

-- Runtime checks also exercise the compiled well-founded decoder. They add
-- no theorem or axiom; all general soundness theorems are kernel checked above.
#guard checkCode (encodeSentence (.add (.var 0) (.neg (.var 0)), .zero))
#guard decodeTerm 4 == none
#guard !(checkCode (Nat.pair 4 0))
#guard substituteCode 0 (encodeSentence (.var 0, .var 0)) (encodeTerm (.neg (.var 1))) ==
  some (encodeSentence (.neg (.var 1), .neg (.var 1)))

-- Explicit scope: checker adequacy quantifies over ALL full admitted native
-- states; the same full Specification governs compiled events.
example (compact : Bool) (e : Sentence) :
    check e = true ↔ ∀ s : (datum compact).State,
      (datum compact).Admissible s → Holds s e := check_iff_valid compact e

example (compact : Bool) (s t : (datum compact).State) (e : Sentence) :
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification (pack s e)
      ((packetDatum compact).basis, pack t e) ↔
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification s
      ((datum compact).basis, t) := pack_event_iff s t e
