import NativeJointProofChecker
import NativeJointCodecs

/-! Exact numeral proof codes and numeric logical proof checking. No numeric
code is accepted merely because it is well formed. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointProofCodecs
open NativeJointSyntax NativeJointProofChecker NativeJointCodecs NativeUniquePairCodecs

def proofToWire : Proof → Wire
  | .hyp a0 => .add (.var 0) (.var a0)
  | .truth => .add (.var 1) (.zero)
  | .absurd a0 => .add (.var 2) (proofToWire a0)
  | .conjIntro a0 a1 => .add (.var 3) (.add (proofToWire a0) (proofToWire a1))
  | .conjLeft a0 a1 => .add (.var 4) (.add (formulaToWire a0) (proofToWire a1))
  | .conjRight a0 a1 => .add (.var 5) (.add (formulaToWire a0) (proofToWire a1))
  | .impIntro a0 => .add (.var 6) (proofToWire a0)
  | .impElim a0 a1 a2 => .add (.var 7) (.add (formulaToWire a0) (.add (proofToWire a1) (proofToWire a2)))
  | .allIntro a0 => .add (.var 8) (proofToWire a0)
  | .allElim a0 a1 a2 a3 => .add (.var 9) (.add (tyToWire a0) (.add (formulaToWire a1) (.add (termToWire a2) (proofToWire a3))))
  | .exIntro a0 a1 => .add (.var 10) (.add (termToWire a0) (proofToWire a1))
  | .exElim a0 a1 a2 a3 => .add (.var 11) (.add (tyToWire a0) (.add (formulaToWire a1) (.add (proofToWire a2) (proofToWire a3))))
  | .eqRefl => .add (.var 12) (.zero)
  | .eqSymm a0 => .add (.var 13) (proofToWire a0)
  | .eqTrans a0 a1 a2 => .add (.var 14) (.add (termToWire a0) (.add (proofToWire a1) (proofToWire a2)))
  | .eqSubst a0 a1 a2 a3 a4 a5 => .add (.var 15) (.add (tyToWire a0) (.add (formulaToWire a1) (.add (termToWire a2) (.add (termToWire a3) (.add (proofToWire a4) (proofToWire a5))))))
  | .beta => .add (.var 16) (.zero)
  | .fstPair => .add (.var 17) (.zero)
  | .sndPair => .add (.var 18) (.zero)
  | .prodExt a0 a1 => .add (.var 19) (.add (proofToWire a0) (proofToWire a1))
  | .funExt a0 => .add (.var 20) (proofToWire a0)

def proofFromWire : Wire → Option Proof
  | .add (.var 0) (.var a0) => some (.hyp a0)
  | .add (.var 1) (.zero) => some (.truth)
  | .add (.var 2) (a0) => do
      let a0 ← proofFromWire a0
      return .absurd a0
  | .add (.var 3) (.add (a0) (a1)) => do
      let a0 ← proofFromWire a0
      let a1 ← proofFromWire a1
      return .conjIntro a0 a1
  | .add (.var 4) (.add (a0) (a1)) => do
      let a0 ← formulaFromWire a0
      let a1 ← proofFromWire a1
      return .conjLeft a0 a1
  | .add (.var 5) (.add (a0) (a1)) => do
      let a0 ← formulaFromWire a0
      let a1 ← proofFromWire a1
      return .conjRight a0 a1
  | .add (.var 6) (a0) => do
      let a0 ← proofFromWire a0
      return .impIntro a0
  | .add (.var 7) (.add (a0) (.add (a1) (a2))) => do
      let a0 ← formulaFromWire a0
      let a1 ← proofFromWire a1
      let a2 ← proofFromWire a2
      return .impElim a0 a1 a2
  | .add (.var 8) (a0) => do
      let a0 ← proofFromWire a0
      return .allIntro a0
  | .add (.var 9) (.add (a0) (.add (a1) (.add (a2) (a3)))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← termFromWire a2
      let a3 ← proofFromWire a3
      return .allElim a0 a1 a2 a3
  | .add (.var 10) (.add (a0) (a1)) => do
      let a0 ← termFromWire a0
      let a1 ← proofFromWire a1
      return .exIntro a0 a1
  | .add (.var 11) (.add (a0) (.add (a1) (.add (a2) (a3)))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← proofFromWire a2
      let a3 ← proofFromWire a3
      return .exElim a0 a1 a2 a3
  | .add (.var 12) (.zero) => some (.eqRefl)
  | .add (.var 13) (a0) => do
      let a0 ← proofFromWire a0
      return .eqSymm a0
  | .add (.var 14) (.add (a0) (.add (a1) (a2))) => do
      let a0 ← termFromWire a0
      let a1 ← proofFromWire a1
      let a2 ← proofFromWire a2
      return .eqTrans a0 a1 a2
  | .add (.var 15) (.add (a0) (.add (a1) (.add (a2) (.add (a3) (.add (a4) (a5)))))) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      let a2 ← termFromWire a2
      let a3 ← termFromWire a3
      let a4 ← proofFromWire a4
      let a5 ← proofFromWire a5
      return .eqSubst a0 a1 a2 a3 a4 a5
  | .add (.var 16) (.zero) => some (.beta)
  | .add (.var 17) (.zero) => some (.fstPair)
  | .add (.var 18) (.zero) => some (.sndPair)
  | .add (.var 19) (.add (a0) (a1)) => do
      let a0 ← proofFromWire a0
      let a1 ← proofFromWire a1
      return .prodExt a0 a1
  | .add (.var 20) (a0) => do
      let a0 ← proofFromWire a0
      return .funExt a0
  | _ => none

theorem proof_wire_roundtrip (p : Proof) : proofFromWire (proofToWire p) = some p := by
  induction p with
  | hyp a0 =>
    rfl
  | truth =>
    rfl
  | absurd a0 ih0 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => some (Proof.absurd a0)) = _
    rw [ih0]
    rfl
  | conjIntro a0 a1 ih0 ih1 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjIntro a0 a1))) = _
    rw [ih0]
    change (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjIntro a0 a1)) = _
    rw [ih1]
    rfl
  | conjLeft a0 a1 ih1 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjLeft a0 a1))) = _
    rw [formula_wire_roundtrip]
    change (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjLeft a0 a1)) = _
    rw [ih1]
    rfl
  | conjRight a0 a1 ih1 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjRight a0 a1))) = _
    rw [formula_wire_roundtrip]
    change (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.conjRight a0 a1)) = _
    rw [ih1]
    rfl
  | impIntro a0 ih0 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => some (Proof.impIntro a0)) = _
    rw [ih0]
    rfl
  | impElim a0 a1 a2 ih1 ih2 =>
    change (formulaFromWire (formulaToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.impElim a0 a1 a2)))) = _
    rw [formula_wire_roundtrip]
    change (proofFromWire (proofToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.impElim a0 a1 a2))) = _
    rw [ih1]
    change (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.impElim a0 a1 a2)) = _
    rw [ih2]
    rfl
  | allIntro a0 ih0 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => some (Proof.allIntro a0)) = _
    rw [ih0]
    rfl
  | allElim a0 a1 a2 a3 ih3 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3)))) = _
    rw [formula_wire_roundtrip]
    change (termFromWire (termToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3))) = _
    rw [term_wire_roundtrip]
    change (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.allElim a0 a1 a2 a3)) = _
    rw [ih3]
    rfl
  | exIntro a0 a1 ih1 =>
    change (termFromWire (termToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.exIntro a0 a1))) = _
    rw [term_wire_roundtrip]
    change (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.exIntro a0 a1)) = _
    rw [ih1]
    rfl
  | exElim a0 a1 a2 a3 ih2 ih3 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3)))) = _
    rw [formula_wire_roundtrip]
    change (proofFromWire (proofToWire a2) >>= fun a2 => (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3))) = _
    rw [ih2]
    change (proofFromWire (proofToWire a3) >>= fun a3 => some (Proof.exElim a0 a1 a2 a3)) = _
    rw [ih3]
    rfl
  | eqRefl =>
    rfl
  | eqSymm a0 ih0 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => some (Proof.eqSymm a0)) = _
    rw [ih0]
    rfl
  | eqTrans a0 a1 a2 ih1 ih2 =>
    change (termFromWire (termToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2)))) = _
    rw [term_wire_roundtrip]
    change (proofFromWire (proofToWire a1) >>= fun a1 => (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2))) = _
    rw [ih1]
    change (proofFromWire (proofToWire a2) >>= fun a2 => some (Proof.eqTrans a0 a1 a2)) = _
    rw [ih2]
    rfl
  | eqSubst a0 a1 a2 a3 a4 a5 ih4 ih5 =>
    change (tyFromWire (tyToWire a0) >>= fun a0 => (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => (proofFromWire (proofToWire a4) >>= fun a4 => (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))))))) = _
    rw [ty_wire_roundtrip]
    change (formulaFromWire (formulaToWire a1) >>= fun a1 => (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => (proofFromWire (proofToWire a4) >>= fun a4 => (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)))))) = _
    rw [formula_wire_roundtrip]
    change (termFromWire (termToWire a2) >>= fun a2 => (termFromWire (termToWire a3) >>= fun a3 => (proofFromWire (proofToWire a4) >>= fun a4 => (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))))) = _
    rw [term_wire_roundtrip]
    change (termFromWire (termToWire a3) >>= fun a3 => (proofFromWire (proofToWire a4) >>= fun a4 => (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)))) = _
    rw [term_wire_roundtrip]
    change (proofFromWire (proofToWire a4) >>= fun a4 => (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5))) = _
    rw [ih4]
    change (proofFromWire (proofToWire a5) >>= fun a5 => some (Proof.eqSubst a0 a1 a2 a3 a4 a5)) = _
    rw [ih5]
    rfl
  | beta =>
    rfl
  | fstPair =>
    rfl
  | sndPair =>
    rfl
  | prodExt a0 a1 ih0 ih1 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.prodExt a0 a1))) = _
    rw [ih0]
    change (proofFromWire (proofToWire a1) >>= fun a1 => some (Proof.prodExt a0 a1)) = _
    rw [ih1]
    rfl
  | funExt a0 ih0 =>
    change (proofFromWire (proofToWire a0) >>= fun a0 => some (Proof.funExt a0)) = _
    rw [ih0]
    rfl

def proofPayloadCodec : Tokens.Codec Proof where
  tokens := fun p => Tokens.term.tokens (proofToWire p)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let p ← proofFromWire wire
    return (p, rest)
  bounded := fun p => Tokens.term.bounded (proofToWire p)
  roundtrip := by
    intro p rest
    change (Tokens.term.parse (Tokens.term.tokens (proofToWire p) ++ rest) >>= fun w =>
      proofFromWire w.1 >>= fun q => some (q, w.2)) = _
    rw [Tokens.term.roundtrip]
    change (proofFromWire (proofToWire p) >>= fun q => some (q, rest)) = _
    rw [proof_wire_roundtrip]
    rfl

def proofCodec : Tokens.Codec Proof := Tokens.tag 14 (by decide) (Tokens.tag 14 (by decide) proofPayloadCodec)
def encodeProof (p : Proof) : Nat := Tokens.encode proofCodec p
def decodeProof (n : Nat) : Option Proof := Tokens.decode proofCodec n
theorem decodeProof_encode (p : Proof) : decodeProof (encodeProof p) = some p :=
  Tokens.decode_encode proofCodec p
theorem encodeProof_injective {p q : Proof} (h : encodeProof p = encodeProof q) : p = q :=
  Tokens.encode_injective proofCodec h

def rawCheck (proofCode formulaCode : Nat) : Bool :=
  match decodeProof proofCode, decodeFormula formulaCode with
  | some p, some f => NativeJointProofChecker.check p f
  | _, _ => false

theorem rawCheck_encode (p : Proof) (f : Formula) :
    rawCheck (encodeProof p) (encodeFormula f) = NativeJointProofChecker.check p f := by
  unfold rawCheck
  rw [decodeProof_encode, decodeFormula_encode]

theorem rawCheck_sound (ops : NativeJointTypedMeaning.ScalarOps Scalar)
    (proofCode formulaCode : Nat) (h : rawCheck proofCode formulaCode = true) :
    ∃ f, decodeFormula formulaCode = some f ∧
      NativeJointTypedMeaning.RawHolds (Index := Index) ops .nil f := by
  unfold rawCheck at h
  cases hp : decodeProof proofCode with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some p =>
    cases hf : decodeFormula formulaCode with
    | none => simp only [hp, hf, Bool.false_eq_true] at h
    | some f =>
      simp only [hp, hf] at h
      exact ⟨f, rfl, check_sound ops p f h⟩

end Concise.NativeJointProofCodecs
