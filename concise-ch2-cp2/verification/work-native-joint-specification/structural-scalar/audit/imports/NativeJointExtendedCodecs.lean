import NativeJointExtensibleChecker
import NativeJointCodecs

/-! Exact numeral serialization of all 22 generic extended raw proof tags.
The rule payload codec is explicit and carries only a serialization roundtrip,
never a truth or acceptance assertion. Decoded proofs are checked normally. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointExtendedCodecs
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeUniquePairCodecs

structure RuleCodec (RuleCode : Type) where
  encode : RuleCode → Nat
  decode : Nat → Option RuleCode
  decode_encode : ∀ code, decode (encode code) = some code

variable {RuleCode : Type}

def proofToWire (codec : RuleCodec RuleCode) : (Proof RuleCode) → Wire
  | .hyp a0 => .add (.var 0) (.var a0)
  | .truth => .add (.var 1) (.zero)
  | .absurd a0 => .add (.var 2) ((proofToWire codec) a0)
  | .conjIntro a0 a1 => .add (.var 3) (.add ((proofToWire codec) a0) ((proofToWire codec) a1))
  | .conjLeft a0 a1 => .add (.var 4) (.add (formulaToWire a0) ((proofToWire codec) a1))
  | .conjRight a0 a1 => .add (.var 5) (.add (formulaToWire a0) ((proofToWire codec) a1))
  | .impIntro a0 => .add (.var 6) ((proofToWire codec) a0)
  | .impElim a0 a1 a2 => .add (.var 7) (.add (formulaToWire a0) (.add ((proofToWire codec) a1) ((proofToWire codec) a2)))
  | .allIntro a0 => .add (.var 8) ((proofToWire codec) a0)
  | .allElim a0 a1 a2 a3 => .add (.var 9) (.add (tyToWire a0) (.add (formulaToWire a1) (.add (termToWire a2) ((proofToWire codec) a3))))
  | .exIntro a0 a1 => .add (.var 10) (.add (termToWire a0) ((proofToWire codec) a1))
  | .exElim a0 a1 a2 a3 => .add (.var 11) (.add (tyToWire a0) (.add (formulaToWire a1) (.add ((proofToWire codec) a2) ((proofToWire codec) a3))))
  | .eqRefl => .add (.var 12) (.zero)
  | .eqSymm a0 => .add (.var 13) ((proofToWire codec) a0)
  | .eqTrans a0 a1 a2 => .add (.var 14) (.add (termToWire a0) (.add ((proofToWire codec) a1) ((proofToWire codec) a2)))
  | .eqSubst a0 a1 a2 a3 a4 a5 => .add (.var 15) (.add (tyToWire a0) (.add (formulaToWire a1) (.add (termToWire a2) (.add (termToWire a3) (.add ((proofToWire codec) a4) ((proofToWire codec) a5))))))
  | .beta => .add (.var 16) (.zero)
  | .fstPair => .add (.var 17) (.zero)
  | .sndPair => .add (.var 18) (.zero)
  | .prodExt a0 a1 => .add (.var 19) (.add ((proofToWire codec) a0) ((proofToWire codec) a1))
  | .funExt a0 => .add (.var 20) ((proofToWire codec) a0)
  | .rule a0 => .add (.var 21) (.var (codec.encode a0))

def proofFromWire (codec : RuleCodec RuleCode) : Wire → Option (Proof RuleCode)
  | .add (.var 0) (.var a0) => some (.hyp a0)
  | .add (.var 1) (.zero) => some (.truth)
  | .add (.var 2) (a0) => do
      let a0 ← (proofFromWire codec) a0
      return .absurd a0
  | .add (.var 3) (.add (a0) (a1)) => do
      let a0 ← (proofFromWire codec) a0
      let a1 ← (proofFromWire codec) a1
      return .conjIntro a0 a1
  | .add (.var 4) (.add (a0) (a1)) => do
      let a0 ← formulaFromWire a0
      let a1 ← (proofFromWire codec) a1
      return .conjLeft a0 a1
  | .add (.var 5) (.add (a0) (a1)) => do
      let a0 ← formulaFromWire a0
      let a1 ← (proofFromWire codec) a1
      return .conjRight a0 a1
  | .add (.var 6) (a0) => do
      let a0 ← (proofFromWire codec) a0
      return .impIntro a0
  | .add (.var 7) (.add (a0) (.add (a1) (a2))) => do
      let a0 ← formulaFromWire a0
      let a1 ← (proofFromWire codec) a1
      let a2 ← (proofFromWire codec) a2
      return .impElim a0 a1 a2
  | .add (.var 8) (a0) => do
      let a0 ← (proofFromWire codec) a0
      return .allIntro a0
  | .add (.var 9) (.add (a0) (.add (a1) (.add (a2) (a3)))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← termFromWire a2
      let a3 ← (proofFromWire codec) a3
      return .allElim a0 a1 a2 a3
  | .add (.var 10) (.add (a0) (a1)) => do
      let a0 ← termFromWire a0
      let a1 ← (proofFromWire codec) a1
      return .exIntro a0 a1
  | .add (.var 11) (.add (a0) (.add (a1) (.add (a2) (a3)))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← (proofFromWire codec) a2
      let a3 ← (proofFromWire codec) a3
      return .exElim a0 a1 a2 a3
  | .add (.var 12) (.zero) => some (.eqRefl)
  | .add (.var 13) (a0) => do
      let a0 ← (proofFromWire codec) a0
      return .eqSymm a0
  | .add (.var 14) (.add (a0) (.add (a1) (a2))) => do
      let a0 ← termFromWire a0
      let a1 ← (proofFromWire codec) a1
      let a2 ← (proofFromWire codec) a2
      return .eqTrans a0 a1 a2
  | .add (.var 15) (.add (a0) (.add (a1) (.add (a2) (.add (a3) (.add (a4) (a5)))))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← termFromWire a2
      let a3 ← termFromWire a3
      let a4 ← (proofFromWire codec) a4
      let a5 ← (proofFromWire codec) a5
      return .eqSubst a0 a1 a2 a3 a4 a5
  | .add (.var 16) (.zero) => some (.beta)
  | .add (.var 17) (.zero) => some (.fstPair)
  | .add (.var 18) (.zero) => some (.sndPair)
  | .add (.var 19) (.add (a0) (a1)) => do
      let a0 ← (proofFromWire codec) a0
      let a1 ← (proofFromWire codec) a1
      return .prodExt a0 a1
  | .add (.var 20) (a0) => do
      let a0 ← (proofFromWire codec) a0
      return .funExt a0
  | .add (.var 21) (.var a0) => (codec.decode a0).map Proof.rule
  | _ => none

theorem proof_wire_roundtrip (codec : RuleCodec RuleCode) (p : (Proof RuleCode)) : (proofFromWire codec) ((proofToWire codec) p) = some p := by
  induction p with
  | hyp a0 =>
    rfl
  | truth =>
    rfl
  | absurd a0 ih0 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => some (Proof.absurd a0)) = _
    rw [ih0]
    rfl
  | conjIntro a0 a1 ih0 ih1 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjIntro a0 a1))) = _
    rw [ih0]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjIntro a0 a1)) = _
    rw [ih1]
    rfl
  | conjLeft a0 a1 ih1 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjLeft a0 a1))) = _
    rw [formula_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjLeft a0 a1)) = _
    rw [ih1]
    rfl
  | conjRight a0 a1 ih1 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjRight a0 a1))) = _
    rw [formula_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.conjRight a0 a1)) = _
    rw [ih1]
    rfl
  | impIntro a0 ih0 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => some (Proof.impIntro a0)) = _
    rw [ih0]
    rfl
  | impElim a0 a1 a2 ih1 ih2 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.impElim a0 a1 a2)))) = _
    rw [formula_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.impElim a0 a1 a2))) = _
    rw [ih1]
    change ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.impElim a0 a1 a2)) = _
    rw [ih2]
    rfl
  | allIntro a0 ih0 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => some (Proof.allIntro a0)) = _
    rw [ih0]
    rfl
  | allElim a0 a1 a2 a3 ih3 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3)))) = _
    rw [formula_wire_roundtrip]
    change (termFromWire (termToWire a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3))) = _
    rw [term_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3)) = _
    rw [ih3]
    rfl
  | exIntro a0 a1 ih1 =>
    change (termFromWire (termToWire a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.exIntro a0 a1))) = _
    rw [term_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.exIntro a0 a1)) = _
    rw [ih1]
    rfl
  | exElim a0 a1 a2 a3 ih2 ih3 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3)))) = _
    rw [formula_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3))) = _
    rw [ih2]
    change ((proofFromWire codec) ((proofToWire codec) a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3)) = _
    rw [ih3]
    rfl
  | eqRefl =>
    rfl
  | eqSymm a0 ih0 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => some (Proof.eqSymm a0)) = _
    rw [ih0]
    rfl
  | eqTrans a0 a1 a2 ih1 ih2 =>
    change (termFromWire (termToWire a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2)))) = _
    rw [term_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2))) = _
    rw [ih1]
    change ((proofFromWire codec) ((proofToWire codec) a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2)) = _
    rw [ih2]
    rfl
  | eqSubst a0 a1 a2 a3 a4 a5 ih4 ih5 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => ((proofFromWire codec) ((proofToWire codec) a4) >>= fun a4 => ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => ((proofFromWire codec) ((proofToWire codec) a4) >>= fun a4 => ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)))))) = _
    rw [formula_wire_roundtrip]
    change (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => ((proofFromWire codec) ((proofToWire codec) a4) >>= fun a4 => ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))))) = _
    rw [term_wire_roundtrip]
    change (termFromWire (termToWire a3) >>= fun a3 => ((proofFromWire codec) ((proofToWire codec) a4) >>= fun a4 => ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)))) = _
    rw [term_wire_roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) a4) >>= fun a4 => ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))) = _
    rw [ih4]
    change ((proofFromWire codec) ((proofToWire codec) a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)) = _
    rw [ih5]
    rfl
  | beta =>
    rfl
  | fstPair =>
    rfl
  | sndPair =>
    rfl
  | prodExt a0 a1 ih0 ih1 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.prodExt a0 a1))) = _
    rw [ih0]
    change ((proofFromWire codec) ((proofToWire codec) a1) >>= fun a1 => some (Proof.prodExt a0 a1)) = _
    rw [ih1]
    rfl
  | funExt a0 ih0 =>
    change ((proofFromWire codec) ((proofToWire codec) a0) >>= fun a0 => some (Proof.funExt a0)) = _
    rw [ih0]
    rfl
  | rule code =>
    change (codec.decode (codec.encode code)).map Proof.rule = _
    rw [codec.decode_encode]
    rfl


def proofPayloadCodec (codec : RuleCodec RuleCode) : Tokens.Codec (Proof RuleCode) where
  tokens := fun p => Tokens.term.tokens ((proofToWire codec) p)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let p ← (proofFromWire codec) wire
    return (p, rest)
  bounded := fun p => Tokens.term.bounded ((proofToWire codec) p)
  roundtrip := by
    intro p rest
    change (Tokens.term.parse (Tokens.term.tokens ((proofToWire codec) p) ++ rest) >>= fun w =>
      (proofFromWire codec) w.1 >>= fun q => some (q, w.2)) = _
    rw [Tokens.term.roundtrip]
    change ((proofFromWire codec) ((proofToWire codec) p) >>= fun q => some (q, rest)) = _
    rw [(proof_wire_roundtrip codec)]
    rfl

def proofCodec (codec : RuleCodec RuleCode) : Tokens.Codec (Proof RuleCode) := Tokens.tag 14 (by decide) (Tokens.tag 13 (by decide) (proofPayloadCodec codec))
def encodeProof (codec : RuleCodec RuleCode) (p : (Proof RuleCode)) : Nat := Tokens.encode (proofCodec codec) p
def decodeProof (codec : RuleCodec RuleCode) (n : Nat) : Option (Proof RuleCode) := Tokens.decode (proofCodec codec) n
theorem decodeProof_encode (codec : RuleCodec RuleCode) (p : (Proof RuleCode)) : (decodeProof codec) ((encodeProof codec) p) = some p :=
  Tokens.decode_encode (proofCodec codec) p
theorem encodeProof_injective (codec : RuleCodec RuleCode) {p q : (Proof RuleCode)} (h : (encodeProof codec) p = (encodeProof codec) q) : p = q :=
  Tokens.encode_injective (proofCodec codec) h

def rawCheck (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) : Bool :=
  match decodeProof codec proofCode, decodeFormula formulaCode with
  | some p, some f => check inferRule p f
  | _, _ => false

theorem rawCheck_encode (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (p : Proof RuleCode) (f : Formula) :
    rawCheck codec inferRule (encodeProof codec p) (encodeFormula f) = check inferRule p f := by
  unfold rawCheck
  rw [decodeProof_encode, decodeFormula_encode]

theorem rawCheck_decoded (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ p f, decodeProof codec proofCode = some p ∧ decodeFormula formulaCode = some f ∧
      check inferRule p f = true := by
  unfold rawCheck at h
  cases hp : decodeProof codec proofCode with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some p =>
    cases hf : decodeFormula formulaCode with
    | none => simp only [hp, hf, Bool.false_eq_true] at h
    | some f =>
      simp only [hp, hf] at h
      exact ⟨p, f, rfl, rfl, h⟩

theorem rawCheck_sound (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (ops : NativeJointTypedMeaning.ScalarOps Scalar)
    (hr : RuleSound (Index := Index) ops inferRule)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ f, decodeFormula formulaCode = some f ∧
      NativeJointTypedMeaning.RawHolds (Index := Index) ops .nil f := by
  obtain ⟨p, f, _, hf, hc⟩ := rawCheck_decoded codec inferRule proofCode formulaCode h
  exact ⟨f, hf, check_sound ops hr p f hc⟩

end Concise.NativeJointExtendedCodecs
