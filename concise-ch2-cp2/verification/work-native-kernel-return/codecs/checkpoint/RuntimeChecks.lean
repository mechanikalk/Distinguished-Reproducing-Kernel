import NativeEqualityCodecs
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace NativeEqualityCodecChecks
open Concise.NativeGeometryCore Concise.NativeEqualityCodecs

def inverseProblem : Concise.NativeEqualityProblemCore.Problem where
  parameters := [0, 1]
  guards := []
  premises := [(.var 0, .var 1)]
  left := .inv (.var 0)
  right := .inv (.var 1)

def inverseProof : Concise.NativeEqualityCore.Proof := .inv (.premise 0)

theorem raw_inverse_accepted : checkCode (encodeProof inverseProof) (encodeProblem inverseProblem) = true := by decide

theorem raw_missing_premise_rejected :
    checkCode (encodeProof inverseProof) (encodeProblem {inverseProblem with premises := []}) = false := by decide

theorem raw_changed_conclusion_rejected :
    checkCode (encodeProof inverseProof) (encodeProblem {inverseProblem with right := .one}) = false := by decide

theorem missing_raw_proof_rejected : checkCode 0 (encodeProblem inverseProblem) = false := by decide

theorem missing_raw_problem_rejected : checkCode (encodeProof inverseProof) 0 = false := by decide

theorem swapped_code_kinds_rejected :
    checkCode (encodeProblem inverseProblem) (encodeProof inverseProof) = false := by decide

theorem proof_as_problem_rejected : (decodeProblem (encodeProof inverseProof)).isNone = true := by decide

theorem problem_as_proof_rejected : (decodeProof (encodeProblem inverseProblem)).isNone = true := by decide

theorem unknown_wire_tag_rejected : (proofFromWire (.add (.var 10) .zero)).isNone = true := by decide

theorem malformed_premise_payload_rejected : (proofFromWire (.add (.var 0) .zero)).isNone = true := by decide

theorem malformed_ideal_list_rejected :
    (proofFromWire (.add (.var 1) (.add .zero (.add .zero .one)))).isNone = true := by decide

theorem malformed_binary_payload_rejected :
    (proofFromWire (.add (.var 4) (proofToWire (.refl .zero)))).isNone = true := by decide

theorem truncated_raw_proof_rejected :
    (decodeProof (Concise.NativeGeometryCodecs.pack [10])).isNone = true := by decide

theorem extra_raw_proof_suffix_rejected :
    (decodeProof (Concise.NativeGeometryCodecs.pack (proofCodec.tokens inverseProof ++ [0]))).isNone = true := by decide

theorem extra_raw_problem_suffix_rejected :
    (decodeProblem (Concise.NativeGeometryCodecs.pack (problemCodec.tokens inverseProblem ++ [0]))).isNone = true := by decide

def allConstructors : List Concise.NativeEqualityCore.Proof :=
  [.premise 19, .ideal (.var 7) (.var 8) [.one, .inv (.var 3)], .refl (.var 21),
   .symm (.premise 3), .trans (.premise 0) (.premise 1), .neg (.refl .zero),
   .add (.refl .one) (.refl .zero), .mul (.premise 0) (.premise 2),
   .inv (.premise 0), .conj (.refl (.var 5))]

def roundtrips (p : Concise.NativeEqualityCore.Proof) : Bool :=
  match decodeProof (encodeProof p) with
  | none => false
  | some q => decide (proofToWire q = proofToWire p)

theorem all_constructor_payloads_roundtrip : allConstructors.all roundtrips = true := by decide

end NativeEqualityCodecChecks
