import NativeJointDecidable

/-! Executable checking of generic logical proof trees. Certificates contain
only syntax and rule tags; they carry no Lean proofs, truth oracle or geometric
opcode. Scalar reflection and list induction will be separate extensions. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointProofChecker
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointSubstitution NativeJointDerivation

inductive Proof where
  | hyp : Nat → Proof
  | truth : Proof
  | absurd : Proof → Proof
  | conjIntro : Proof → Proof → Proof
  | conjLeft : Formula → Proof → Proof
  | conjRight : Formula → Proof → Proof
  | impIntro : Proof → Proof
  | impElim : Formula → Proof → Proof → Proof
  | allIntro : Proof → Proof
  | allElim : Ty → Formula → Term → Proof → Proof
  | exIntro : Term → Proof → Proof
  | exElim : Ty → Formula → Proof → Proof → Proof
  | eqRefl : Proof
  | eqSymm : Proof → Proof
  | eqTrans : Term → Proof → Proof → Proof
  | eqSubst : Ty → Formula → Term → Term → Proof → Proof → Proof
  | beta : Proof
  | fstPair : Proof
  | sndPair : Proof
  | prodExt : Proof → Proof → Proof
  | funExt : Proof → Proof

def castProof (p : TypedFormula Γ) (q : TypedFormula Γ) (d : Derivation Γ Δ q) :
    Option (Derivation Γ Δ p) := if h : q = p then some (h ▸ d) else none

def lookupHyp (Γ : List Ty) : (Δ : List (TypedFormula Γ)) → Nat →
    Option (Σ p, Derivation Γ Δ p)
  | [], _ => none
  | p :: _, 0 => some ⟨p, .hyp⟩
  | _ :: Δ, n + 1 => do
      let ⟨p, d⟩ ← lookupHyp Γ Δ n
      return ⟨p, .weaken d⟩

def checkTyped (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) :
    Proof → Option (Derivation Γ Δ p)
  | .hyp n => do
      let ⟨q, d⟩ ← lookupHyp Γ Δ n
      castProof p q d
  | .truth => castProof p .truth .truth
  | .absurd d => do return .absurd (← checkTyped Γ Δ .falsity d)
  | .conjIntro dp dq => do
      let .conj a b := p | none
      return .conjIntro (← checkTyped Γ Δ a dp) (← checkTyped Γ Δ b dq)
  | .conjLeft other d => do
      let q ← elaborateFormula Γ other
      return .conjLeft (← checkTyped Γ Δ (.conj p q) d)
  | .conjRight other d => do
      let q ← elaborateFormula Γ other
      return .conjRight (← checkTyped Γ Δ (.conj q p) d)
  | .impIntro d => do
      let .imp a b := p | none
      return .impIntro (← checkTyped Γ (a :: Δ) b d)
  | .impElim premise di dp => do
      let q ← elaborateFormula Γ premise
      return .impElim (← checkTyped Γ Δ (.imp q p) di) (← checkTyped Γ Δ q dp)
  | .allIntro d => do
      let .all a body := p | none
      return .allIntro (← checkTyped (a :: Γ) (shiftContext Δ) body d)
  | .allElim a body argument d => do
      let q ← elaborateFormula (a :: Γ) body
      let t ← expect a (← elaborate Γ argument)
      let proof ← checkTyped Γ Δ (.all a q) d
      castProof p (substFormula (single t) q) (.allElim t proof)
  | .exIntro argument d => do
      let .ex a body := p | none
      let t ← expect a (← elaborate Γ argument)
      return .exIntro t (← checkTyped Γ Δ (substFormula (single t) body) d)
  | .exElim a body de db => do
      let q ← elaborateFormula (a :: Γ) body
      return .exElim (← checkTyped Γ Δ (.ex a q) de)
        (← checkTyped (a :: Γ) (q :: shiftContext Δ) (renameFormula (fun v => .succ v) p) db)
  | .eqRefl => do
      let .eq s t := p | none
      castProof (.eq s t) (.eq s s) (.eqRefl s)
  | .eqSymm d => do
      let .eq s t := p | none
      return .eqSymm (← checkTyped Γ Δ (.eq t s) d)
  | .eqTrans middle ds dt => do
      let .eq (a := a) s t := p | none
      let m ← expect a (← elaborate Γ middle)
      return .eqTrans (← checkTyped Γ Δ (.eq s m) ds) (← checkTyped Γ Δ (.eq m t) dt)
  | .eqSubst a body left right de dp => do
      let q ← elaborateFormula (a :: Γ) body
      let s ← expect a (← elaborate Γ left)
      let t ← expect a (← elaborate Γ right)
      let equality ← checkTyped Γ Δ (.eq s t) de
      let premise ← checkTyped Γ Δ (substFormula (single s) q) dp
      castProof p (substFormula (single t) q) (.eqSubst q equality premise)
  | .beta => do
      let .eq (.app (.lam body) t) rhs := p | none
      castProof (.eq (.app (.lam body) t) rhs)
        (.eq (.app (.lam body) t) (substTerm (single t) body)) (.beta body t)
  | .fstPair => do
      let .eq (.fst (.pair s t)) rhs := p | none
      castProof (.eq (.fst (.pair s t)) rhs) (.eq (.fst (.pair s t)) s) (.fstPair s t)
  | .sndPair => do
      let .eq (.snd (.pair s t)) rhs := p | none
      castProof (.eq (.snd (.pair s t)) rhs) (.eq (.snd (.pair s t)) t) (.sndPair s t)
  | .prodExt ds dt => do
      let .eq (a := .prod _ _) s t := p | none
      return .prodExt (← checkTyped Γ Δ (.eq (.fst s) (.fst t)) ds)
        (← checkTyped Γ Δ (.eq (.snd s) (.snd t)) dt)
  | .funExt d => do
      let .eq (a := .arrow a _) s t := p | none
      return .funExt (← checkTyped (a :: Γ) (shiftContext Δ)
        (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
          (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) d)

def check (proof : Proof) (formula : Formula) : Bool :=
  match elaborateFormula [] formula with
  | none => false
  | some p => (checkTyped [] [] p proof).isSome

theorem check_sound (ops : ScalarOps Scalar) (proof : Proof) (formula : Formula)
    (h : check proof formula = true) : RawHolds (Index := Index) ops .nil formula := by
  unfold check at h
  cases he : elaborateFormula [] formula with
  | none => simp only [he, Bool.false_eq_true] at h
  | some p =>
    rw [he] at h
    cases hd : checkTyped [] [] p proof with
    | none => simp only [hd, Option.isSome_none, Bool.false_eq_true] at h
    | some d => exact ⟨p, he, closed_sound ops d⟩

end Concise.NativeJointProofChecker
