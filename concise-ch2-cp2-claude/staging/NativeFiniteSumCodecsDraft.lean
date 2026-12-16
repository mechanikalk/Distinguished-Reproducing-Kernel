import Concise.NativeFiniteSumCore
import Concise.NativeEqualityCodecs

/-! Exact numeral encoding of all six finite-sum problem fields, including the
unbounded-length row binder. Proofs retain the generic equality derivation codec. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeFiniteSumCodecs
open NativeGeometryCore NativeIdealCore NativeUniquePairCodecs

abbrev ProblemWire := List Nat × (List Nat × (List Term × (List NativeIdealCore.Equation × (Term × Term))))

def problemToWire (p : NativeFiniteSumCore.Problem) : ProblemWire :=
  (p.parameters, p.binders, p.guards, p.premises, p.left, p.right)

def problemFromWire (w : ProblemWire) : NativeFiniteSumCore.Problem where
  parameters := w.1
  binders := w.2.1
  guards := w.2.2.1
  premises := w.2.2.2.1
  left := w.2.2.2.2.1
  right := w.2.2.2.2.2

theorem problem_wire_roundtrip (p : NativeFiniteSumCore.Problem) :
    problemFromWire (problemToWire p) = p := by
  cases p
  rfl

def problemWireCodec : Tokens.Codec ProblemWire :=
  Tokens.pair (Tokens.list Tokens.index)
    (Tokens.pair (Tokens.list Tokens.index)
      (Tokens.pair (Tokens.list Tokens.term)
        (Tokens.pair (Tokens.list (Tokens.pair Tokens.term Tokens.term))
          (Tokens.pair Tokens.term Tokens.term))))

abbrev proofCodec := NativeEqualityCodecs.proofCodec

def problemCodec : Tokens.Codec NativeFiniteSumCore.Problem :=
  Tokens.tag 12 (by decide)
    (Tokens.map problemWireCodec problemToWire problemFromWire problem_wire_roundtrip)

def encodeProof (p : NativeEqualityCore.Proof) : Nat := Tokens.encode proofCodec p
def decodeProof (n : Nat) : Option NativeEqualityCore.Proof := Tokens.decode proofCodec n
def encodeProblem (p : NativeFiniteSumCore.Problem) : Nat := Tokens.encode problemCodec p
def decodeProblem (n : Nat) : Option NativeFiniteSumCore.Problem := Tokens.decode problemCodec n

theorem decodeProof_encode (p : NativeEqualityCore.Proof) : decodeProof (encodeProof p) = some p :=
  Tokens.decode_encode proofCodec p

theorem decodeProblem_encode (p : NativeFiniteSumCore.Problem) :
    decodeProblem (encodeProblem p) = some p := Tokens.decode_encode problemCodec p

theorem encodeProof_injective {p q : NativeEqualityCore.Proof}
    (h : encodeProof p = encodeProof q) : p = q := Tokens.encode_injective proofCodec h

theorem encodeProblem_injective {p q : NativeFiniteSumCore.Problem}
    (h : encodeProblem p = encodeProblem q) : p = q := Tokens.encode_injective problemCodec h

/-- Decode both complete objects before invoking the generic equality checker. -/
def checkCode (proofCode problemCode : Nat) : Bool :=
  match decodeProof proofCode, decodeProblem problemCode with
  | some p, some problem => NativeFiniteSumCore.check p problem
  | _, _ => false

theorem checkCode_encoded (p : NativeEqualityCore.Proof) (problem : NativeFiniteSumCore.Problem) :
    checkCode (encodeProof p) (encodeProblem problem) = NativeFiniteSumCore.check p problem := by
  unfold checkCode
  rw [decodeProof_encode, decodeProblem_encode]

theorem checkCode_decoded {q n : Nat} (h : checkCode q n = true) :
    ∃ p problem, decodeProof q = some p ∧ decodeProblem n = some problem ∧
      NativeFiniteSumCore.check p problem = true := by
  cases hp : decodeProof q with
  | none =>
    unfold checkCode at h
    rw [hp] at h
    cases hproblem : decodeProblem n <;> rw [hproblem] at h <;> cases h
  | some p =>
    cases hproblem : decodeProblem n with
    | none =>
      unfold checkCode at h
      rw [hp, hproblem] at h
      cases h
    | some problem =>
      refine ⟨p, problem, rfl, rfl, ?_⟩
      unfold checkCode at h
      rw [hp, hproblem] at h
      exact h

theorem checkCode_problem {q : Nat} {problem : NativeFiniteSumCore.Problem}
    (h : checkCode q (encodeProblem problem) = true) :
    ∃ p, decodeProof q = some p ∧ NativeFiniteSumCore.check p problem = true := by
  obtain ⟨p, problem', hp, hproblem, hc⟩ := checkCode_decoded h
  rw [decodeProblem_encode] at hproblem
  cases Option.some.inj hproblem
  exact ⟨p, hp, hc⟩

end Concise.NativeFiniteSumCodecs
