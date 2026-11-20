import Drk.Papers.Logicality

/-! Native numeral arithmetic, numerical substitution, explicit checked proofs
and full reproductive witnesses. No arithmetic truth model, soundness premise,
induction axiom, or unprovability premise is supplied. -/

#print axioms Drk.Logicality.NativeArithmetic.scalarSection_apply
#print axioms Drk.Logicality.NativeArithmetic.readOrigin_scalarSection
#print axioms Drk.Logicality.NativeArithmetic.scalarSection_add
#print axioms Drk.Logicality.NativeArithmetic.scalarSection_injective
#print axioms Drk.Logicality.NativeArithmetic.naturalSection_zero
#print axioms Drk.Logicality.NativeArithmetic.naturalSection_succ
#print axioms Drk.Logicality.NativeArithmetic.naturalSection_injective
#print axioms Drk.Logicality.NativeArithmetic.naturalSection_add
#print axioms Drk.Logicality.NativeArithmetic.constantPart_scalarSection
#print axioms Drk.Logicality.NativeArithmetic.sectionProduct_scalarSection
#print axioms Drk.Logicality.NativeArithmetic.naturalSection_mul
#print axioms Drk.Logicality.NativeArithmetic.readOrigin_sectionMap
#print axioms Drk.Logicality.NativeArithmetic.sectionMap_scalarSection
#print axioms Drk.Logicality.NativeArithmetic.sectionMap_constantPart
#print axioms Drk.Logicality.NativeArithmetic.sectionMap_sectionProduct
#print axioms Drk.Logicality.NativeArithmetic.arithmeticHolds_iff_residual_zero
#print axioms Drk.Logicality.NativeArithmetic.denoteA_constant
#print axioms Drk.Logicality.NativeArithmetic.denoteA_closedValue
#print axioms Drk.Logicality.NativeArithmetic.denoteA_successor
#print axioms Drk.Logicality.NativeArithmetic.arithmeticHolds_successor_iff
#print axioms Drk.Logicality.NativeArithmetic.replaceArithmetic_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.denoteA_substitute
#print axioms Drk.Logicality.NativeArithmetic.arithmeticHolds_substitute
#print axioms Drk.Logicality.NativeArithmetic.successor_replaceArithmetic
#print axioms Drk.Logicality.NativeArithmetic.decode_encodeATerm
#print axioms Drk.Logicality.NativeArithmetic.encodeATerm_injective
#print axioms Drk.Logicality.NativeArithmetic.decode_encodeEquation
#print axioms Drk.Logicality.NativeArithmetic.encodeEquation_injective
#print axioms Drk.Logicality.NativeArithmetic.numericalSubstitutionCode_encode
#print axioms Drk.Logicality.NativeArithmetic.selfSubstitutionCode_encode
#print axioms Drk.Logicality.NativeArithmetic.decode_selfSubstitution
#print axioms Drk.Logicality.NativeArithmetic.numericalSubstitution_meaning
#print axioms Drk.Logicality.NativeArithmetic.replaced_numeral
#print axioms Drk.Logicality.NativeArithmetic.selfInstance_meaning
#print axioms Drk.Logicality.NativeArithmetic.checkClosed_sound
#print axioms Drk.Logicality.NativeArithmetic.inferAProof_sound
#print axioms Drk.Logicality.NativeArithmetic.decode_encodeAProof
#print axioms Drk.Logicality.NativeArithmetic.encodeAProof_injective
#print axioms Drk.Logicality.NativeArithmetic.checkArithmeticProof_encode
#print axioms Drk.Logicality.NativeArithmetic.checkArithmeticProof_iff
#print axioms Drk.Logicality.NativeArithmetic.checkArithmeticProof_sound
#print axioms Drk.Logicality.NativeArithmetic.inferAProof_numericalInstance
#print axioms Drk.Logicality.NativeArithmetic.checked_numericalInstance
#print axioms Drk.Logicality.NativeArithmetic.checked_selfInstance
#print axioms Drk.Logicality.NativeArithmetic.numericalProofCode_encode
#print axioms Drk.Logicality.NativeArithmetic.decode_numericalProofCode
#print axioms Drk.Logicality.NativeArithmetic.checked_numericalCodes
#print axioms Drk.Logicality.NativeArithmetic.checked_literals_equal
#print axioms Drk.Logicality.NativeArithmetic.eraseArithmetic_packet
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_equationCode
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_proofCode
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_injective
#print axioms Drk.Logicality.NativeArithmetic.successor_arithmeticPacket
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_event_iff
#print axioms Drk.Logicality.NativeArithmetic.orbit_arithmeticPacket
#print axioms Drk.Logicality.NativeArithmetic.arithmeticPacket_truth_iff
#print axioms Drk.Logicality.NativeArithmetic.checked_arithmeticPacket_truth
#print axioms Drk.Logicality.NativeArithmetic.checked_arithmetic_reproduction
#print axioms Drk.Logicality.NativeArithmetic.checkedCode_reproductiveWitness
#print axioms Drk.Logicality.NativeArithmetic.checked_arithmetic_history
#print axioms Drk.Logicality.NativeArithmetic.checked_selfInstance_reproduction

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

-- Runtime tests cover acceptance, incorrect calculation, mismatched conclusion,
-- a broken transitivity link, and numerical substitution of BOTH codes.
private def calculation : Equation := (.plus (.lit 2) (.times (.lit 3) (.lit 4)), .lit 14)
private def calculationProof : AProof := .closed calculation
#guard checkArithmeticProof (encodeAProof calculationProof) (encodeEquation calculation)
#guard inferAProof (.closed (.plus (.lit 2) (.lit 2), .lit 5)) == none
#guard !(checkArithmeticProof (encodeAProof calculationProof) (encodeEquation (.lit 0, .lit 1)))
#guard inferAProof (.trans (.refl (.lit 0)) (.refl (.lit 1))) == none
#guard inferAProof (.closed (.ref 0, .lit 0)) == none
#guard checkArithmeticProof
  (numericalProofCode 0 (encodeAProof (.addComm (.ref 0) (.lit 1))) 7)
  (encodeEquation (.plus (.lit 7) (.lit 1), .plus (.lit 1) (.lit 7)))
#guard selfSubstitutionCode (encodeEquation (.ref 0, .ref 0)) ==
  some (encodeEquation (selfInstance (.ref 0, .ref 0)))
#guard decodeAProof (encodeAProof (.times (.symm calculationProof) (.refl (.lit 2)))) ==
  some (.times (.symm calculationProof) (.refl (.lit 2)))

-- The same facts also have kernel-checked proofs, using executable reduction
-- and the general code-roundtrip theorem, without native_decide axioms.
example : checkArithmeticProof (encodeAProof calculationProof) (encodeEquation calculation) = true := by
  rw [checkArithmeticProof_encode]
  decide

example (pCode m n : ℕ)
    (h : checkArithmeticProof pCode (encodeEquation (.lit m, .lit n)) = true) : m = n :=
  checked_literals_equal pCode m n h

-- All original native sections are retained by the representation.
example (compact : Bool) (s : (datum compact).State) (e : Equation) (p : AProof) (i : ℕ) :
    (arithmeticPacket s e p).content (.inl i) = s.content i := rfl

-- Full Specification, not an abbreviated closure/action condition.
example (compact : Bool) (s t : (datum compact).State) (e : Equation) (p : AProof) :
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification (arithmeticPacket s e p)
      ((arithmeticDatum compact).basis, arithmeticPacket t e p) ↔
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification s ((datum compact).basis, t) :=
  arithmeticPacket_event_iff s t e p

-- Raw codes, not assumed parsed proof objects, produce full reproductive witnesses.
example (compact : Bool) (s : (datum compact).State) (hs : (datum compact).Admissible s)
    (pCode eCode : ℕ) (h : checkArithmeticProof pCode eCode = true) :
    ∃ p e, decodeAProof pCode = some p ∧ decodeEquation eCode = some e ∧
      (arithmeticDatum compact).Event (arithmeticPacket s e p)
        (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 :=
  checkedCode_reproductiveWitness s hs pCode eCode h
