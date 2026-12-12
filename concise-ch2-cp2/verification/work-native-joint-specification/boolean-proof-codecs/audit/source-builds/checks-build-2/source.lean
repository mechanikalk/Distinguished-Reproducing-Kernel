import NativeJointBooleanProofCodecs
import NativeJointExtendedCodecChecks

set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointBooleanProofCodecChecks
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs
open NativeJointExtendedCodecChecks (boolCodec truthRule)

abbrev run := NativeJointBooleanProofCodecs.rawCheck boolCodec truthRule

theorem valid_rule_checked :
    run (encodeProof boolCodec (.rule true)) (encodeFormula .truth) = true := by rfl

theorem unavailable_rule_rejected :
    run (encodeProof boolCodec (.rule false)) (encodeFormula .truth) = false := by rfl

theorem wrong_conclusion_rejected :
    run (encodeProof boolCodec (.rule true)) (encodeFormula .falsity) = false := by rfl

theorem malformed_proof_rejected : run 0 (encodeFormula .truth) = false := by rfl

theorem malformed_formula_rejected :
    run (encodeProof boolCodec (.rule true)) 0 = false := by rfl

theorem ill_typed_formula_rejected :
    run (encodeProof boolCodec (.rule true)) (encodeFormula (.eq .zero (.boolean true))) = false := by rfl

theorem unequal_reflexivity_rejected :
    run (encodeProof boolCodec .eqRefl) (encodeFormula (.eq .zero .one)) = false := by rfl

theorem unavailable_hypothesis_rejected :
    run (encodeProof boolCodec (.hyp 0)) (encodeFormula .truth) = false := by rfl

theorem accepted_transfers (proof : Proof Bool) (formula : Formula)
    (h : NativeJointBooleanChecker.check truthRule proof formula = true) :
    run (encodeProof boolCodec proof) (encodeFormula formula) = true := by
  exact (NativeJointBooleanProofCodecs.rawCheck_encode boolCodec truthRule proof formula).trans h

end Concise.NativeJointBooleanProofCodecChecks
