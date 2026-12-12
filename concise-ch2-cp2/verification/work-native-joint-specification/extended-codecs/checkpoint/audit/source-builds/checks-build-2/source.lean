import NativeJointExtendedCodecs

/-! Generic serialization and numeric checking probes, with an explicit tiny
rule codec and inference function. No geometric certificate is imported. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointExtendedCodecChecks
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs
open NativeUniquePairCodecs

def boolCodec : RuleCodec Bool where
  encode b := if b then 1 else 0
  decode
    | 0 => some false
    | 1 => some true
    | _ => none
  decode_encode b := by cases b <;> rfl

def truthRule : RuleInference Bool := fun _ _ b =>
  if b then some .truth else none

def samples : List (Proof Bool) := [
  .hyp 3, .truth, .absurd .truth, .conjIntro .truth .truth,
  .conjLeft .truth .truth, .conjRight .falsity .truth,
  .impIntro .truth, .impElim .truth .truth .truth, .allIntro .truth,
  .allElim .scalar .truth .one .truth, .exIntro .one .truth,
  .exElim .index .truth .truth .truth, .eqRefl, .eqSymm .eqRefl,
  .eqTrans .one .eqRefl .eqRefl,
  .eqSubst .scalar (.eq (.bound 0) .one) .zero .one .eqRefl .eqRefl,
  .beta, .fstPair, .sndPair, .prodExt .eqRefl .eqRefl,
  .funExt .eqRefl, .rule true]

theorem all_twenty_two_wire_tags_roundtrip :
    samples.map (fun p => proofFromWire boolCodec (proofToWire boolCodec p)) =
      samples.map some := by rfl

theorem numeric_rule_roundtrip :
    decodeProof boolCodec (encodeProof boolCodec (.rule true)) = some (.rule true) := by rfl

theorem unknown_wire_tag_rejected :
    proofFromWire boolCodec (.add (.var 22) .zero) = none := by rfl

theorem malformed_rule_payload_rejected :
    proofFromWire boolCodec (.add (.var 21) (.add .zero .zero)) = none := by rfl

theorem invalid_rule_code_rejected :
    proofFromWire boolCodec (.add (.var 21) (.var 2)) = none := by rfl

theorem wrong_equality_arity_rejected :
    proofFromWire boolCodec (.add (.var 15) .zero) = none := by rfl

theorem zero_numeral_rejected : decodeProof boolCodec 0 = none := by rfl

theorem nonempty_suffix_rejected (p : Proof Bool) :
    decodeProof boolCodec (NativeGeometryCodecs.pack ((proofCodec boolCodec).tokens p ++ [0])) = none :=
  Tokens.decode_suffix (proofCodec boolCodec) p [0] ⟨by decide, True.intro⟩ (by decide)

theorem valid_rule_checked :
    rawCheck boolCodec truthRule (encodeProof boolCodec (.rule true))
      (encodeFormula .truth) = true := by rfl

theorem unavailable_rule_rejected :
    rawCheck boolCodec truthRule (encodeProof boolCodec (.rule false))
      (encodeFormula .truth) = false := by rfl

theorem wrong_conclusion_rejected :
    rawCheck boolCodec truthRule (encodeProof boolCodec (.rule true))
      (encodeFormula .falsity) = false := by rfl

theorem ill_typed_formula_rejected :
    rawCheck boolCodec truthRule (encodeProof boolCodec (.rule true))
      (encodeFormula (.eq (.boolean true) .one)) = false := by rfl

theorem malformed_formula_numeral_rejected :
    rawCheck boolCodec truthRule (encodeProof boolCodec (.rule true)) 0 = false := by rfl

theorem malformed_proof_numeral_rejected :
    rawCheck boolCodec truthRule 0 (encodeFormula .truth) = false := by rfl

theorem decoded_unproved_statement_rejected :
    rawCheck boolCodec truthRule (encodeProof boolCodec .eqRefl)
      (encodeFormula (.eq .zero .one)) = false := by rfl

end Concise.NativeJointExtendedCodecChecks
