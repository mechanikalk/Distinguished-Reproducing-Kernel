import Concise.NativeIdealCore
import Concise.NativeGeometrySemantics

/-! Uniform soundness for checked combinations of equality premises. The
interpretation uses the existing complex field and guarded scalar semantics. -/
noncomputable section
namespace Concise.NativeIdealSemantics
open NativeGeometryCore NativeGeometrySemantics NativeIdealCore

def EqHolds (ρ : Nat → ℂ) (equations : List Equation) : Prop :=
  ∀ e ∈ equations, evalTerm ρ e.1 = evalTerm ρ e.2

theorem eqHolds_nil (ρ : Nat → ℂ) : EqHolds ρ [] := by
  intro e he
  cases he

theorem eqHolds_cons (ρ : Nat → ℂ) (e : Equation) (es : List Equation) :
    EqHolds ρ (e :: es) ↔
      evalTerm ρ e.1 = evalTerm ρ e.2 ∧ EqHolds ρ es := by
  constructor
  · intro h
    exact ⟨h e (List.mem_cons_self), fun a ha => h a (List.mem_cons_of_mem e ha)⟩
  · rintro ⟨he, hes⟩ a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      exact he
    · exact hes a ha

theorem eqHolds_append (ρ : Nat → ℂ) (es fs : List Equation) :
    EqHolds ρ (es ++ fs) ↔ EqHolds ρ es ∧ EqHolds ρ fs := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left fs he),
      fun e he => h e (List.mem_append_right es he)⟩
  · rintro ⟨he, hf⟩ e h
    rcases List.mem_append.mp h with h | h
    · exact he e h
    · exact hf e h

theorem eval_difference (ρ : Nat → ℂ) (a b : Term) :
    evalTerm ρ (difference a b) = evalTerm ρ a - evalTerm ρ b := by
  rfl

theorem eval_combination_zero (ρ : Nat → ℂ) (es : List Equation)
    (ms : List Term) (hes : EqHolds ρ es) :
    evalTerm ρ (combination es ms) = 0 := by
  induction es generalizing ms with
  | nil => rfl
  | cons e es ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      obtain ⟨he, ht⟩ := (eqHolds_cons ρ e es).1 hes
      simp only [combination, evalTerm, diff, difference, he, add_neg_cancel,
        mul_zero, zero_add]
      exact ih ms ht

/-- Exact-length checking is retained in the executable rule. Soundness also
holds for a truncated zero combination, but such a certificate is rejected. -/
theorem check_sound (ρ : Nat → ℂ) (guards : Context) (equations : List Equation)
    (multipliers : List Term) (a b : Term)
    (hguards : ContextHolds ρ guards) (hequations : EqHolds ρ equations)
    (hcheck : NativeIdealCore.check guards equations multipliers a b = true) :
    evalTerm ρ a = evalTerm ρ b := by
  simp only [NativeIdealCore.check, Bool.and_eq_true] at hcheck
  have hidentity : checkEq guards (difference a b) (combination equations multipliers) = true :=
    hcheck.2
  have h := checkEq_sound ρ guards (difference a b) (combination equations multipliers)
    hguards hidentity
  rw [eval_difference, eval_combination_zero ρ equations multipliers hequations] at h
  exact sub_eq_zero.mp h

end Concise.NativeIdealSemantics
