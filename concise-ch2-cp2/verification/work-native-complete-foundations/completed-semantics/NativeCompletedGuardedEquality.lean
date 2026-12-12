import NativeCompletedRationalNormalization
import NativeCompletedEqualityMeaning

/-! Soundness of every original equality-proof constructor, with real field
inverses. Context guards and equation premises retain their exact meanings;
no PolynomialSafe or empty-guard restriction remains. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeCompletedGuardedEquality
open NativeGeometryCore NativeIdealCore NativeEqualityCore
open NativeCompletedScalarAlgebra NativeCompletedPolynomialMeaning
open NativeCompletedRationalNormalization
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup

abbrev EqHolds := NativeCompletedEqualityMeaning.EqHolds NativeCompletedScalarAlgebra.inverse
abbrev ResultHolds := NativeCompletedEqualityMeaning.ResultHolds NativeCompletedScalarAlgebra.inverse

theorem ideal_check_sound (ρ : Nat → Carrier) (guards : Context) (equations : List Equation)
    (multipliers : List Term) (a b : Term)
    (hg : ContextHolds ρ guards) (he : EqHolds ρ equations)
    (h : NativeIdealCore.check guards equations multipliers a b = true) : E ρ a = E ρ b := by
  simp only [NativeIdealCore.check,Bool.and_eq_true] at h
  have hc := NativeCompletedRationalNormalization.checkEq_sound ρ guards _ _ hg h.2
  unfold E at hc
  rw [NativeCompletedEqualityMeaning.eval_combination_zero NativeCompletedScalarAlgebra.inverse ρ equations multipliers he] at hc
  change E ρ a + -E ρ b = 0 at hc
  grind

theorem infer_sound (ρ : Nat → Carrier) (guards : Context) (equations : List Equation)
    (hg : ContextHolds ρ guards) (he : EqHolds ρ equations) (p : NativeEqualityCore.Proof) :
    ResultHolds ρ (NativeEqualityCore.infer guards equations p) := by
  induction p with
  | premise i =>
    intro e h
    exact he e (NativeCompletedEqualityMeaning.lookup_mem i equations e h)
  | ideal a b m =>
    intro e h
    simp only [NativeEqualityCore.infer] at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact ideal_check_sound ρ guards equations m a b hg he hc
    next => cases h
  | refl t =>
    intro e h
    cases Option.some.inj h
    rfl
  | symm p ih =>
    intro e h
    cases hp : NativeEqualityCore.infer guards equations p with
    | none => simp [NativeEqualityCore.infer,hp] at h
    | some a =>
      simp only [NativeEqualityCore.infer,hp,Option.map_some] at h
      cases Option.some.inj h
      exact (ih a hp).symm
  | trans p q ihp ihq =>
    exact NativeCompletedEqualityMeaning.join_sound NativeCompletedScalarAlgebra.inverse ρ _ _ ihp ihq
  | neg p ih =>
    exact NativeCompletedEqualityMeaning.unary_sound NativeCompletedScalarAlgebra.inverse ρ .neg Neg.neg (fun _ => rfl) _ ih
  | add p q ihp ihq =>
    exact NativeCompletedEqualityMeaning.binary_sound NativeCompletedScalarAlgebra.inverse ρ .add (· + ·) (fun _ _ => rfl) _ _ ihp ihq
  | mul p q ihp ihq =>
    exact NativeCompletedEqualityMeaning.binary_sound NativeCompletedScalarAlgebra.inverse ρ .mul (· * ·) (fun _ _ => rfl) _ _ ihp ihq
  | inv p ih =>
    exact NativeCompletedEqualityMeaning.unary_sound NativeCompletedScalarAlgebra.inverse ρ .inv NativeCompletedScalarAlgebra.inverse (fun _ => rfl) _ ih
  | conj p ih =>
    exact NativeCompletedEqualityMeaning.unary_sound NativeCompletedScalarAlgebra.inverse ρ .conj star (fun _ => rfl) _ ih

theorem check_sound (ρ : Nat → Carrier) (guards : Context) (equations : List Equation)
    (p : NativeEqualityCore.Proof) (a b : Term) (hg : ContextHolds ρ guards)
    (he : EqHolds ρ equations) (h : NativeEqualityCore.check guards equations p a b = true) :
    E ρ a = E ρ b := infer_sound ρ guards equations hg he p (a,b) (of_decide_eq_true h)

end Concise.NativeCompletedGuardedEquality
