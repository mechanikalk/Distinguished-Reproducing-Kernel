import NativeJointSubstitution

/-! Generic natural deduction with typed binders and equality. Every rule has
a semantic proof for arbitrary scalar operations and index carriers. No rule
names the datum, a geometric theorem, or a distinguished certificate. This
intrinsic derivation language is not yet a numeric proof decoder/checker. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointDerivation
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution

def shiftContext (Δ : List (TypedFormula Γ)) : List (TypedFormula (a :: Γ)) :=
  Δ.map (renameFormula (fun v => .succ v))

inductive Derivation : (Γ : List Ty) → List (TypedFormula Γ) → TypedFormula Γ → Type where
  | hyp : Derivation Γ (p :: Δ) p
  | weaken : Derivation Γ Δ p → Derivation Γ (q :: Δ) p
  | truth : Derivation Γ Δ .truth
  | absurd : Derivation Γ Δ .falsity → Derivation Γ Δ p
  | conjIntro : Derivation Γ Δ p → Derivation Γ Δ q → Derivation Γ Δ (.conj p q)
  | conjLeft : Derivation Γ Δ (.conj p q) → Derivation Γ Δ p
  | conjRight : Derivation Γ Δ (.conj p q) → Derivation Γ Δ q
  | impIntro : Derivation Γ (p :: Δ) q → Derivation Γ Δ (.imp p q)
  | impElim : Derivation Γ Δ (.imp p q) → Derivation Γ Δ p → Derivation Γ Δ q
  | allIntro : Derivation (a :: Γ) (shiftContext Δ) p → Derivation Γ Δ (.all a p)
  | allElim (t : TypedTerm Γ a) : Derivation Γ Δ (.all a p) →
      Derivation Γ Δ (substFormula (single t) p)
  | exIntro (t : TypedTerm Γ a) : Derivation Γ Δ (substFormula (single t) p) →
      Derivation Γ Δ (.ex a p)
  | exElim : Derivation Γ Δ (.ex a p) →
      Derivation (a :: Γ) (p :: shiftContext Δ) (renameFormula (fun v => .succ v) q) →
      Derivation Γ Δ q
  | eqRefl (t : TypedTerm Γ a) : Derivation Γ Δ (.eq t t)
  | eqSymm : Derivation Γ Δ (.eq s t) → Derivation Γ Δ (.eq t s)
  | eqTrans : Derivation Γ Δ (.eq s t) → Derivation Γ Δ (.eq t u) → Derivation Γ Δ (.eq s u)
  | eqSubst (p : TypedFormula (a :: Γ)) : Derivation Γ Δ (.eq s t) →
      Derivation Γ Δ (substFormula (single s) p) → Derivation Γ Δ (substFormula (single t) p)
  | beta (body : TypedTerm (a :: Γ) b) (t : TypedTerm Γ a) :
      Derivation Γ Δ (.eq (.app (.lam body) t) (substTerm (single t) body))
  | fstPair (s : TypedTerm Γ a) (t : TypedTerm Γ b) : Derivation Γ Δ (.eq (.fst (.pair s t)) s)
  | sndPair (s : TypedTerm Γ a) (t : TypedTerm Γ b) : Derivation Γ Δ (.eq (.snd (.pair s t)) t)
  | prodExt {s t : TypedTerm Γ (.prod a b)} :
      Derivation Γ Δ (.eq (.fst s) (.fst t)) →
      Derivation Γ Δ (.eq (.snd s) (.snd t)) → Derivation Γ Δ (.eq s t)
  | funExt {s t : TypedTerm Γ (.arrow a b)} :
      Derivation (a :: Γ) (shiftContext Δ)
        (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
          (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) →
      Derivation Γ Δ (.eq s t)

def ContextHolds (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ) :
    List (TypedFormula Γ) → Prop
  | [] => True
  | p :: Δ => evalFormula ops p ρ ∧ ContextHolds ops ρ Δ

theorem shiftContext_holds (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (Δ : List (TypedFormula Γ)) (h : ContextHolds ops ρ Δ) (x : Carrier Scalar Index a) :
    ContextHolds ops (.cons x ρ) (shiftContext Δ) := by
  induction Δ with
  | nil => exact True.intro
  | cons p Δ ih =>
    exact ⟨(renameFormula_sound ops p (fun v => .succ v) ρ (.cons x ρ)
      (fun _ => rfl)).mpr h.1, ih h.2⟩

theorem sound (ops : ScalarOps Scalar) (d : Derivation Γ Δ p)
    (ρ : Env Scalar Index Γ) (h : ContextHolds ops ρ Δ) : evalFormula ops p ρ := by
  induction d with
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

theorem closed_sound (ops : ScalarOps Scalar) (d : Derivation [] [] p) :
    evalFormula (Index := Index) ops p .nil := sound ops d .nil True.intro

end Concise.NativeJointDerivation
