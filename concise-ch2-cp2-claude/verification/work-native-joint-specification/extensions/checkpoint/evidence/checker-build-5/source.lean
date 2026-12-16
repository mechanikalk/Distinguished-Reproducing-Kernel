import NativeJointExtensible

/-! Every nested logical node is checked recursively using the same explicitly
provided inference procedure. Rule leaves are accepted only for the exact typed
conclusion inferred in their current binder and hypothesis contexts. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointExtensible
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointDerivation (shiftContext)
universe u

inductive Proof (RuleCode : Type u) where
  | hyp : Nat → Proof RuleCode
  | truth : Proof RuleCode
  | absurd : Proof RuleCode → Proof RuleCode
  | conjIntro : Proof RuleCode → Proof RuleCode → Proof RuleCode
  | conjLeft : Formula → Proof RuleCode → Proof RuleCode
  | conjRight : Formula → Proof RuleCode → Proof RuleCode
  | impIntro : Proof RuleCode → Proof RuleCode
  | impElim : Formula → Proof RuleCode → Proof RuleCode → Proof RuleCode
  | allIntro : Proof RuleCode → Proof RuleCode
  | allElim : Ty → Formula → Term → Proof RuleCode → Proof RuleCode
  | exIntro : Term → Proof RuleCode → Proof RuleCode
  | exElim : Ty → Formula → Proof RuleCode → Proof RuleCode → Proof RuleCode
  | eqRefl : Proof RuleCode
  | eqSymm : Proof RuleCode → Proof RuleCode
  | eqTrans : Term → Proof RuleCode → Proof RuleCode → Proof RuleCode
  | eqSubst : Ty → Formula → Term → Term → Proof RuleCode → Proof RuleCode → Proof RuleCode
  | beta : Proof RuleCode
  | fstPair : Proof RuleCode
  | sndPair : Proof RuleCode
  | prodExt : Proof RuleCode → Proof RuleCode → Proof RuleCode
  | funExt : Proof RuleCode → Proof RuleCode

  | rule : RuleCode → Proof RuleCode

variable {RuleCode : Type u}

def castProof (inferRule : RuleInference RuleCode) (p : TypedFormula Γ) (q : TypedFormula Γ) (d : Derivation inferRule Γ Δ q) :
    Option (Derivation inferRule Γ Δ p) := if h : q = p then some (h ▸ d) else none

def lookupHyp (inferRule : RuleInference RuleCode) (Γ : List Ty) : (Δ : List (TypedFormula Γ)) → Nat →
    Option (Σ p, Derivation inferRule Γ Δ p)
  | [], _ => none
  | p :: _, 0 => some ⟨p, .hyp⟩
  | _ :: Δ, n + 1 => do
      let ⟨p, d⟩ ← lookupHyp inferRule Γ Δ n
      return ⟨p, .weaken d⟩

def checkTyped (inferRule : RuleInference RuleCode) (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) :
    Proof RuleCode → Option (Derivation inferRule Γ Δ p)
  | .rule code =>
      match hi : inferRule Γ Δ code with
      | none => none
      | some q => castProof inferRule p q (.rule code hi)
  | .hyp n => do
      let ⟨q, d⟩ ← lookupHyp inferRule Γ Δ n
      castProof inferRule p q d
  | .truth => castProof inferRule p .truth .truth
  | .absurd d => do return .absurd (← checkTyped inferRule Γ Δ .falsity d)
  | .conjIntro dp dq => do
      let .conj a b := p | none
      return .conjIntro (← checkTyped inferRule Γ Δ a dp) (← checkTyped inferRule Γ Δ b dq)
  | .conjLeft other d => do
      let q ← elaborateFormula Γ other
      return .conjLeft (← checkTyped inferRule Γ Δ (.conj p q) d)
  | .conjRight other d => do
      let q ← elaborateFormula Γ other
      return .conjRight (← checkTyped inferRule Γ Δ (.conj q p) d)
  | .impIntro d => do
      let .imp a b := p | none
      return .impIntro (← checkTyped inferRule Γ (a :: Δ) b d)
  | .impElim premise di dp => do
      let q ← elaborateFormula Γ premise
      return .impElim (← checkTyped inferRule Γ Δ (.imp q p) di) (← checkTyped inferRule Γ Δ q dp)
  | .allIntro d => do
      let .all a body := p | none
      return .allIntro (← checkTyped inferRule (a :: Γ) (shiftContext Δ) body d)
  | .allElim a body argument d => do
      let q ← elaborateFormula (a :: Γ) body
      let t ← expect a (← elaborate Γ argument)
      let proof ← checkTyped inferRule Γ Δ (.all a q) d
      castProof inferRule p (substFormula (single t) q) (.allElim t proof)
  | .exIntro argument d => do
      let .ex a body := p | none
      let t ← expect a (← elaborate Γ argument)
      return .exIntro t (← checkTyped inferRule Γ Δ (substFormula (single t) body) d)
  | .exElim a body de db => do
      let q ← elaborateFormula (a :: Γ) body
      return .exElim (← checkTyped inferRule Γ Δ (.ex a q) de)
        (← checkTyped inferRule (a :: Γ) (q :: shiftContext Δ) (renameFormula (fun v => .succ v) p) db)
  | .eqRefl => do
      let .eq s t := p | none
      castProof inferRule (.eq s t) (.eq s s) (.eqRefl s)
  | .eqSymm d => do
      let .eq s t := p | none
      return .eqSymm (← checkTyped inferRule Γ Δ (.eq t s) d)
  | .eqTrans middle ds dt => do
      let .eq (a := a) s t := p | none
      let m ← expect a (← elaborate Γ middle)
      return .eqTrans (← checkTyped inferRule Γ Δ (.eq s m) ds) (← checkTyped inferRule Γ Δ (.eq m t) dt)
  | .eqSubst a body left right de dp => do
      let q ← elaborateFormula (a :: Γ) body
      let s ← expect a (← elaborate Γ left)
      let t ← expect a (← elaborate Γ right)
      let equality ← checkTyped inferRule Γ Δ (.eq s t) de
      let premise ← checkTyped inferRule Γ Δ (substFormula (single s) q) dp
      let result : Derivation inferRule Γ Δ (substFormula (single t) q) :=
        @Derivation.eqSubst RuleCode inferRule a Γ Δ s t q equality premise
      castProof inferRule p (substFormula (single t) q) result
  | .beta => do
      let .eq (.app (.lam body) t) rhs := p | none
      castProof inferRule (.eq (.app (.lam body) t) rhs)
        (.eq (.app (.lam body) t) (substTerm (single t) body)) (.beta body t)
  | .fstPair => do
      let .eq (.fst (.pair s t)) rhs := p | none
      castProof inferRule (.eq (.fst (.pair s t)) rhs) (.eq (.fst (.pair s t)) s) (.fstPair s t)
  | .sndPair => do
      let .eq (.snd (.pair s t)) rhs := p | none
      castProof inferRule (.eq (.snd (.pair s t)) rhs) (.eq (.snd (.pair s t)) t) (.sndPair s t)
  | .prodExt ds dt => do
      let .eq (a := .prod _ _) s t := p | none
      return .prodExt (← checkTyped inferRule Γ Δ (.eq (.fst s) (.fst t)) ds)
        (← checkTyped inferRule Γ Δ (.eq (.snd s) (.snd t)) dt)
  | .funExt d => do
      let .eq (a := .arrow a _) s t := p | none
      return .funExt (← checkTyped inferRule (a :: Γ) (shiftContext Δ)
        (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
          (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) d)

def check (inferRule : RuleInference RuleCode) (proof : Proof RuleCode) (formula : Formula) : Bool :=
  match elaborateFormula [] formula with
  | none => false
  | some p => (checkTyped inferRule [] [] p proof).isSome

theorem check_sound {RuleCode : Type u} {inferRule : RuleInference RuleCode}
    (ops : ScalarOps Scalar)
    (hr : RuleSound (Index := Index) ops inferRule) (proof : Proof RuleCode) (formula : Formula)
    (h : check inferRule proof formula = true) : RawHolds (Index := Index) ops .nil formula := by
  unfold check at h
  cases he : elaborateFormula [] formula with
  | none => simp only [he, Bool.false_eq_true] at h
  | some p =>
    rw [he] at h
    cases hd : checkTyped inferRule [] [] p proof with
    | none => simp only [hd, Option.isSome_none, Bool.false_eq_true] at h
    | some d => exact ⟨p, he, closed_sound ops hr d⟩

end Concise.NativeJointExtensible
