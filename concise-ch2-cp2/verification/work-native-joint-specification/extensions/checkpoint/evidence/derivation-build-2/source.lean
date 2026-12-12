import NativeJointDecidable

/-! Generic logical checking with explicitly sound model rule systems. A rule
code contains syntax/certificates, and inference may inspect the exact current
binder and hypothesis context. This module supplies no geometric or algebraic
rule system. Existing logical constructors and freshness conditions are kept.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointExtensible
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointDerivation (shiftContext ContextHolds shiftContext_holds)
universe u v

abbrev RuleInference (RuleCode : Type u) :=
  (Γ : List Ty) → List (TypedFormula Γ) → RuleCode → Option (TypedFormula Γ)

/-- Soundness is a property of the chosen rule system in the chosen model,
for every context and every actual environment satisfying its hypotheses. -/
def RuleSound {RuleCode : Type u} {Scalar Index : Type v}
    (ops : ScalarOps Scalar) (inferRule : RuleInference RuleCode) : Prop :=
  ∀ (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ),
    inferRule Γ Δ code = some p → ∀ (ρ : Env Scalar Index Γ),
      ContextHolds ops ρ Δ → evalFormula ops p ρ

inductive Derivation {RuleCode : Type u} (inferRule : RuleInference RuleCode) : (Γ : List Ty) → List (TypedFormula Γ) → TypedFormula Γ → Type u where
  | hyp : Derivation inferRule Γ (p :: Δ) p
  | weaken : Derivation inferRule Γ Δ p → Derivation inferRule Γ (q :: Δ) p
  | truth : Derivation inferRule Γ Δ .truth
  | absurd : Derivation inferRule Γ Δ .falsity → Derivation inferRule Γ Δ p
  | conjIntro : Derivation inferRule Γ Δ p → Derivation inferRule Γ Δ q → Derivation inferRule Γ Δ (.conj p q)
  | conjLeft : Derivation inferRule Γ Δ (.conj p q) → Derivation inferRule Γ Δ p
  | conjRight : Derivation inferRule Γ Δ (.conj p q) → Derivation inferRule Γ Δ q
  | impIntro : Derivation inferRule Γ (p :: Δ) q → Derivation inferRule Γ Δ (.imp p q)
  | impElim : Derivation inferRule Γ Δ (.imp p q) → Derivation inferRule Γ Δ p → Derivation inferRule Γ Δ q
  | allIntro : Derivation inferRule (a :: Γ) (shiftContext Δ) p → Derivation inferRule Γ Δ (.all a p)
  | allElim (t : TypedTerm Γ a) : Derivation inferRule Γ Δ (.all a p) →
      Derivation inferRule Γ Δ (substFormula (single t) p)
  | exIntro (t : TypedTerm Γ a) : Derivation inferRule Γ Δ (substFormula (single t) p) →
      Derivation inferRule Γ Δ (.ex a p)
  | exElim : Derivation inferRule Γ Δ (.ex a p) →
      Derivation inferRule (a :: Γ) (p :: shiftContext Δ) (renameFormula (fun v => .succ v) q) →
      Derivation inferRule Γ Δ q
  | eqRefl (t : TypedTerm Γ a) : Derivation inferRule Γ Δ (.eq t t)
  | eqSymm : Derivation inferRule Γ Δ (.eq s t) → Derivation inferRule Γ Δ (.eq t s)
  | eqTrans : Derivation inferRule Γ Δ (.eq s t) → Derivation inferRule Γ Δ (.eq t u) → Derivation inferRule Γ Δ (.eq s u)
  | eqSubst (p : TypedFormula (a :: Γ)) : Derivation inferRule Γ Δ (.eq s t) →
      Derivation inferRule Γ Δ (substFormula (single s) p) → Derivation inferRule Γ Δ (substFormula (single t) p)
  | beta (body : TypedTerm (a :: Γ) b) (t : TypedTerm Γ a) :
      Derivation inferRule Γ Δ (.eq (.app (.lam body) t) (substTerm (single t) body))
  | fstPair (s : TypedTerm Γ a) (t : TypedTerm Γ b) : Derivation inferRule Γ Δ (.eq (.fst (.pair s t)) s)
  | sndPair (s : TypedTerm Γ a) (t : TypedTerm Γ b) : Derivation inferRule Γ Δ (.eq (.snd (.pair s t)) t)
  | prodExt {s t : TypedTerm Γ (.prod a b)} :
      Derivation inferRule Γ Δ (.eq (.fst s) (.fst t)) →
      Derivation inferRule Γ Δ (.eq (.snd s) (.snd t)) → Derivation inferRule Γ Δ (.eq s t)
  | funExt {s t : TypedTerm Γ (.arrow a b)} :
      Derivation inferRule (a :: Γ) (shiftContext Δ)
        (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
          (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) →
      Derivation inferRule Γ Δ (.eq s t)

  | rule (code : RuleCode) : inferRule Γ Δ code = some p → Derivation inferRule Γ Δ p

variable {RuleCode : Type u} {inferRule : RuleInference RuleCode}

theorem sound (ops : ScalarOps Scalar) (hr : RuleSound (Index := Index) ops inferRule)
    (d : Derivation inferRule Γ Δ p)
    (ρ : Env Scalar Index Γ) (h : ContextHolds ops ρ Δ) : evalFormula ops p ρ := by
  induction d with
  | rule code hi => exact hr _ _ code _ hi ρ h
  | hyp => exact h.1
  | weaken d ih => exact ih ρ h.2
  | truth => exact True.intro
  | absurd d ih => exact False.elim (ih ρ h)
  | conjIntro dp dq ip iq => exact ⟨ip ρ h, iq ρ h⟩
  | conjLeft d ih => exact (ih ρ h).1
  | conjRight d ih => exact (ih ρ h).2
  | impIntro d ih => exact fun hp => ih ρ ⟨hp, h⟩
  | impElim di dp ii ip => exact ii ρ h (ip ρ h)
  | allIntro d ih => exact fun x => ih (.cons x ρ) (shiftContext_holds ops ρ _ h x)
  | allElim t d ih => exact (singleFormula_sound ops _ t ρ).mpr (ih ρ h (evalTerm ops t ρ))
  | exIntro t d ih => exact ⟨evalTerm ops t ρ, (singleFormula_sound ops _ t ρ).mp (ih ρ h)⟩
  | exElim de db ie ib =>
    obtain ⟨x, hx⟩ := ie ρ h
    exact (renameFormula_sound ops _ (fun v => .succ v) ρ (.cons x ρ)
      (fun _ => rfl)).mp (ib (.cons x ρ) ⟨hx, shiftContext_holds ops ρ _ h x⟩)
  | eqRefl t => rfl
  | eqSymm d ih => exact (ih ρ h).symm
  | eqTrans ds dt ihs iht => exact (ihs ρ h).trans (iht ρ h)
  | eqSubst p de dp ie ip =>
    apply (singleFormula_sound ops p _ ρ).mpr
    have hp := (singleFormula_sound ops p _ ρ).mp (ip ρ h)
    have he := ie ρ h
    change evalTerm ops _ ρ = evalTerm ops _ ρ at he
    rw [he] at hp
    exact hp
  | beta body t => exact (singleTerm_sound ops body t ρ).symm
  | fstPair s t => rfl
  | sndPair s t => rfl
  | prodExt ds dt ihs iht => exact Prod.ext (ihs ρ h) (iht ρ h)
  | funExt d ih =>
    funext x
    have hx := ih (.cons x ρ) (shiftContext_holds ops ρ _ h x)
    simpa only [evalFormula, evalTerm, Env.get,
      renameTerm_sound ops _ (fun v => .succ v) ρ (.cons x ρ) (fun _ => rfl)] using hx

theorem closed_sound (ops : ScalarOps Scalar)
    (hr : RuleSound (Index := Index) ops inferRule) (d : Derivation inferRule [] [] p) :
    evalFormula (Index := Index) ops p .nil := sound ops hr d .nil True.intro

end Concise.NativeJointExtensible
