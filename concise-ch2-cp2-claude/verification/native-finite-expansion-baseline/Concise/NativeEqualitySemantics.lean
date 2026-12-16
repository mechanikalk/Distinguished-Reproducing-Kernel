import Concise.NativeEqualityCore
import Concise.NativeIdealSemantics

/-! Soundness of explicit equality derivations. Total inverse congruence is
just congruence of a function; it introduces no nonzero hypothesis. -/
noncomputable section
namespace Concise.NativeEqualitySemantics
open NativeGeometryCore NativeGeometrySemantics NativeIdealCore NativeIdealSemantics
open NativeEqualityCore

def ResultHolds (ρ : Nat → ℂ) (result : Option Equation) : Prop :=
  ∀ e, result = some e → evalTerm ρ e.1 = evalTerm ρ e.2

theorem lookup_mem (i : Nat) (es : List Equation) (e : Equation)
    (h : lookup i es = some e) : e ∈ es := by
  induction es generalizing i with
  | nil => cases i <;> cases h
  | cons a es ih =>
    cases i with
    | zero =>
      cases Option.some.inj h
      exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (ih i h)

theorem unary_sound (ρ : Nat → ℂ) (f : Term → Term) (F : ℂ → ℂ)
    (hf : ∀ t, evalTerm ρ (f t) = F (evalTerm ρ t))
    (r : Option Equation) (hr : ResultHolds ρ r) : ResultHolds ρ (unary f r) := by
  intro e he
  cases r with
  | none => simp [unary] at he
  | some a =>
    cases Option.some.inj he
    rw [hf, hf]
    exact congrArg F (hr a rfl)

theorem binary_sound (ρ : Nat → ℂ) (f : Term → Term → Term) (F : ℂ → ℂ → ℂ)
    (hf : ∀ a b, evalTerm ρ (f a b) = F (evalTerm ρ a) (evalTerm ρ b))
    (r s : Option Equation) (hr : ResultHolds ρ r) (hs : ResultHolds ρ s) :
    ResultHolds ρ (binary f r s) := by
  intro e he
  cases r with
  | none => simp [binary] at he
  | some a =>
    cases s with
    | none => simp [binary] at he
    | some b =>
      cases Option.some.inj he
      rw [hf, hf]
      exact congrArg₂ F (hr a rfl) (hs b rfl)

theorem join_sound (ρ : Nat → ℂ) (r s : Option Equation)
    (hr : ResultHolds ρ r) (hs : ResultHolds ρ s) : ResultHolds ρ (join r s) := by
  intro e he
  cases r with
  | none => simp [join] at he
  | some a =>
    cases s with
    | none => simp [join] at he
    | some b =>
      simp only [join] at he
      split at he
      next hab =>
        cases Option.some.inj he
        exact (hr a rfl).trans ((congrArg (evalTerm ρ) hab).trans (hs b rfl))
      next => cases he

theorem infer_sound (ρ : Nat → ℂ) (guards : Context) (equations : List Equation)
    (hg : ContextHolds ρ guards) (he : EqHolds ρ equations) (p : NativeEqualityCore.Proof) :
    ResultHolds ρ (NativeEqualityCore.infer guards equations p) := by
  induction p with
  | premise i =>
    intro e h
    exact he e (lookup_mem i equations e h)
  | ideal a b m =>
    intro e h
    simp only [NativeEqualityCore.infer] at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact NativeIdealSemantics.check_sound ρ guards equations m a b hg he hc
    next => cases h
  | refl t =>
    intro e h
    cases Option.some.inj h
    rfl
  | symm p ih =>
    intro e h
    cases hp : NativeEqualityCore.infer guards equations p with
    | none => simp [NativeEqualityCore.infer, hp] at h
    | some a =>
      simp only [NativeEqualityCore.infer, hp, Option.map_some] at h
      cases Option.some.inj h
      exact (ih a hp).symm
  | trans p q ihp ihq => exact join_sound ρ _ _ ihp ihq
  | neg p ih => exact unary_sound ρ .neg Neg.neg (fun _ => rfl) _ ih
  | add p q ihp ihq => exact binary_sound ρ .add (· + ·) (fun _ _ => rfl) _ _ ihp ihq
  | mul p q ihp ihq => exact binary_sound ρ .mul (· * ·) (fun _ _ => rfl) _ _ ihp ihq
  | inv p ih => exact unary_sound ρ .inv Inv.inv (fun _ => rfl) _ ih
  | conj p ih => exact unary_sound ρ .conj star (fun _ => rfl) _ ih

theorem check_sound (ρ : Nat → ℂ) (guards : Context) (equations : List Equation)
    (p : NativeEqualityCore.Proof) (a b : Term) (hg : ContextHolds ρ guards) (he : EqHolds ρ equations)
    (h : NativeEqualityCore.check guards equations p a b = true) :
    evalTerm ρ a = evalTerm ρ b :=
  infer_sound ρ guards equations hg he p (a, b) (of_decide_eq_true h)

theorem eval_cube (ρ : Nat → ℂ) (t : Term) :
    evalTerm ρ (cube t) = evalTerm ρ t ^ 3 := by
  simp [cube, evalTerm, pow_succ]

theorem eval_kernel (ρ : Nat → ℂ) (compact : Bool) (t : Term) :
    evalTerm ρ (kernel compact t) =
      if compact then (1 + evalTerm ρ t) ^ 3 else ((1 - evalTerm ρ t) ^ 3)⁻¹ := by
  cases compact <;> simp [kernel, evalTerm, eval_cube, sub_eq_add_neg]

end Concise.NativeEqualitySemantics
