import Concise.NativeEqualityProblemCore
import Concise.NativeUniquePairCodecs

/-! Exact numeric codes for arbitrary equality derivations and their complete
quantified conditional problems. The recursive proof wire is an explicitly
tagged term tree; its partial decoder rejects malformed tags and payloads. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeEqualityCodecs
open NativeGeometryCore NativeIdealCore NativeEqualityCore NativeEqualityProblemCore
open NativeUniquePairCodecs

/-- A finite term list has an exact tree representation. -/
def termsToWire : List Term → Term
  | [] => .zero
  | t :: ts => .add t (termsToWire ts)

def termsFromWire : Term → Option (List Term)
  | .zero => some []
  | .add t ts => do
      let tail ← termsFromWire ts
      return t :: tail
  | _ => none

theorem terms_wire_roundtrip (ts : List Term) :
    termsFromWire (termsToWire ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (termsFromWire (termsToWire ts) >>= fun tail => some (t :: tail)) = _
    rw [ih]
    rfl

/-- Each constructor has its own tag, and every constructor field is retained. -/
def proofToWire : NativeEqualityCore.Proof → Term
  | .premise i => .add (.var 0) (.var i)
  | .ideal a b ms => .add (.var 1) (.add a (.add b (termsToWire ms)))
  | .refl t => .add (.var 2) t
  | .symm p => .add (.var 3) (proofToWire p)
  | .trans p q => .add (.var 4) (.add (proofToWire p) (proofToWire q))
  | .neg p => .add (.var 5) (proofToWire p)
  | .add p q => .add (.var 6) (.add (proofToWire p) (proofToWire q))
  | .mul p q => .add (.var 7) (.add (proofToWire p) (proofToWire q))
  | .inv p => .add (.var 8) (proofToWire p)
  | .conj p => .add (.var 9) (proofToWire p)

def proofFromWire : Term → Option NativeEqualityCore.Proof
  | .add (.var 0) (.var i) => some (.premise i)
  | .add (.var 1) (.add a (.add b ms)) => do
      let multipliers ← termsFromWire ms
      return .ideal a b multipliers
  | .add (.var 2) t => some (.refl t)
  | .add (.var 3) p => do
      let p ← proofFromWire p
      return .symm p
  | .add (.var 4) (.add p q) => do
      let p ← proofFromWire p
      let q ← proofFromWire q
      return .trans p q
  | .add (.var 5) p => do
      let p ← proofFromWire p
      return .neg p
  | .add (.var 6) (.add p q) => do
      let p ← proofFromWire p
      let q ← proofFromWire q
      return .add p q
  | .add (.var 7) (.add p q) => do
      let p ← proofFromWire p
      let q ← proofFromWire q
      return .mul p q
  | .add (.var 8) p => do
      let p ← proofFromWire p
      return .inv p
  | .add (.var 9) p => do
      let p ← proofFromWire p
      return .conj p
  | _ => none

theorem proof_wire_roundtrip (p : NativeEqualityCore.Proof) :
    proofFromWire (proofToWire p) = some p := by
  induction p with
  | premise i => rfl
  | ideal a b ms =>
    change (termsFromWire (termsToWire ms) >>= fun xs => some (NativeEqualityCore.Proof.ideal a b xs)) = _
    rw [terms_wire_roundtrip]
    rfl
  | refl t => rfl
  | symm p ih =>
    change (proofFromWire (proofToWire p) >>= fun p => some (NativeEqualityCore.Proof.symm p)) = _
    rw [ih]
    rfl
  | trans p q ihp ihq =>
    change (proofFromWire (proofToWire p) >>= fun p =>
      proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.trans p q)) = _
    rw [ihp]
    change (proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.trans p q)) = _
    rw [ihq]
    rfl
  | neg p ih =>
    change (proofFromWire (proofToWire p) >>= fun p => some (NativeEqualityCore.Proof.neg p)) = _
    rw [ih]
    rfl
  | add p q ihp ihq =>
    change (proofFromWire (proofToWire p) >>= fun p =>
      proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.add p q)) = _
    rw [ihp]
    change (proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.add p q)) = _
    rw [ihq]
    rfl
  | mul p q ihp ihq =>
    change (proofFromWire (proofToWire p) >>= fun p =>
      proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.mul p q)) = _
    rw [ihp]
    change (proofFromWire (proofToWire q) >>= fun q => some (NativeEqualityCore.Proof.mul p q)) = _
    rw [ihq]
    rfl
  | inv p ih =>
    change (proofFromWire (proofToWire p) >>= fun p => some (NativeEqualityCore.Proof.inv p)) = _
    rw [ih]
    rfl
  | conj p ih =>
    change (proofFromWire (proofToWire p) >>= fun p => some (NativeEqualityCore.Proof.conj p)) = _
    rw [ih]
    rfl

def proofPayloadCodec : Tokens.Codec NativeEqualityCore.Proof where
  tokens := fun p => Tokens.term.tokens (proofToWire p)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let p ← proofFromWire wire
    return (p, rest)
  bounded := fun p => Tokens.term.bounded (proofToWire p)
  roundtrip := by
    intro p rest
    change (Tokens.term.parse (Tokens.term.tokens (proofToWire p) ++ rest) >>= fun w =>
      proofFromWire w.1 >>= fun p => some (p, w.2)) = _
    rw [Tokens.term.roundtrip]
    change (proofFromWire (proofToWire p) >>= fun p => some (p, rest)) = _
    rw [proof_wire_roundtrip]
    rfl

abbrev ProblemWire := List Nat × (List Term × (List NativeIdealCore.Equation × (Term × Term)))

def problemToWire (p : NativeEqualityProblemCore.Problem) : ProblemWire :=
  (p.parameters, p.guards, p.premises, p.left, p.right)

def problemFromWire (w : ProblemWire) : NativeEqualityProblemCore.Problem where
  parameters := w.1
  guards := w.2.1
  premises := w.2.2.1
  left := w.2.2.2.1
  right := w.2.2.2.2

theorem problem_wire_roundtrip (p : NativeEqualityProblemCore.Problem) :
    problemFromWire (problemToWire p) = p := by
  cases p
  rfl

def problemWireCodec : Tokens.Codec ProblemWire :=
  Tokens.pair (Tokens.list Tokens.index)
    (Tokens.pair (Tokens.list Tokens.term)
      (Tokens.pair (Tokens.list (Tokens.pair Tokens.term Tokens.term))
        (Tokens.pair Tokens.term Tokens.term)))

def proofCodec : Tokens.Codec NativeEqualityCore.Proof :=
  Tokens.tag 10 (by decide) proofPayloadCodec

def problemCodec : Tokens.Codec NativeEqualityProblemCore.Problem :=
  Tokens.tag 11 (by decide)
    (Tokens.map problemWireCodec problemToWire problemFromWire problem_wire_roundtrip)

def encodeProof (p : NativeEqualityCore.Proof) : Nat := Tokens.encode proofCodec p
def decodeProof (n : Nat) : Option NativeEqualityCore.Proof := Tokens.decode proofCodec n
def encodeProblem (p : NativeEqualityProblemCore.Problem) : Nat := Tokens.encode problemCodec p
def decodeProblem (n : Nat) : Option NativeEqualityProblemCore.Problem := Tokens.decode problemCodec n

theorem decodeProof_encode (p : NativeEqualityCore.Proof) : decodeProof (encodeProof p) = some p :=
  Tokens.decode_encode proofCodec p

theorem decodeProblem_encode (p : NativeEqualityProblemCore.Problem) :
    decodeProblem (encodeProblem p) = some p := Tokens.decode_encode problemCodec p

theorem encodeProof_injective {p q : NativeEqualityCore.Proof}
    (h : encodeProof p = encodeProof q) : p = q := Tokens.encode_injective proofCodec h

theorem encodeProblem_injective {p q : NativeEqualityProblemCore.Problem}
    (h : encodeProblem p = encodeProblem q) : p = q := Tokens.encode_injective problemCodec h

/-- Decode both complete objects before invoking the generic equality checker. -/
def checkCode (proofCode problemCode : Nat) : Bool :=
  match decodeProof proofCode, decodeProblem problemCode with
  | some p, some problem => NativeEqualityProblemCore.check p problem
  | _, _ => false

theorem checkCode_encoded (p : NativeEqualityCore.Proof) (problem : NativeEqualityProblemCore.Problem) :
    checkCode (encodeProof p) (encodeProblem problem) = NativeEqualityProblemCore.check p problem := by
  unfold checkCode
  rw [decodeProof_encode, decodeProblem_encode]

theorem checkCode_decoded {q n : Nat} (h : checkCode q n = true) :
    ∃ p problem, decodeProof q = some p ∧ decodeProblem n = some problem ∧
      NativeEqualityProblemCore.check p problem = true := by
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

theorem checkCode_problem {q : Nat} {problem : NativeEqualityProblemCore.Problem}
    (h : checkCode q (encodeProblem problem) = true) :
    ∃ p, decodeProof q = some p ∧ NativeEqualityProblemCore.check p problem = true := by
  obtain ⟨p, problem', hp, hproblem, hc⟩ := checkCode_decoded h
  rw [decodeProblem_encode] at hproblem
  cases Option.some.inj hproblem
  exact ⟨p, hp, hc⟩

end Concise.NativeEqualityCodecs
