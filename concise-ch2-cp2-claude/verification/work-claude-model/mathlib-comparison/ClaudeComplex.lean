import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import ClaudeSource

/-! The real and complex numbers satisfy the field premise. This comparison uses Mathlib and
Lean's three standard axioms. It is outside the axiom-free entry point and shows only that the
premise is the ordinary one. -/

namespace Concise.ClaudeModel.Comparison
open Concise.ClaudeModel
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

noncomputable instance complexFld : Fld ℂ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  conj := starRingEnd ℂ
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  conj_add := map_add _
  conj_mul := map_mul _
  conj_conj := Complex.conj_conj
  one_ne_zero := one_ne_zero
  dec := fun _ _ => Classical.em _
  aniso := fun a b k => by
    have k' : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]; exact k
    have s : Complex.normSq a + Complex.normSq b = 0 := by exact_mod_cast k'
    have ha := Complex.normSq_nonneg a
    have hb := Complex.normSq_nonneg b
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩
  pyth := fun a b => ⟨(Real.sqrt (Complex.normSq a + Complex.normSq b) : ℂ), by
    show (Real.sqrt (Complex.normSq a + Complex.normSq b) : ℂ) *
        (starRingEnd ℂ) (Real.sqrt (Complex.normSq a + Complex.normSq b) : ℂ) =
      a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b
    rw [Complex.mul_conj, Complex.mul_conj, Complex.mul_conj, Complex.normSq_ofReal,
      Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)),
      Complex.ofReal_add]⟩

noncomputable instance realFld : Fld ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  conj := id
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  one_ne_zero := one_ne_zero
  dec := fun _ _ => Classical.em _
  aniso := fun a b k => by
    have k' : a * a + b * b = 0 := k
    have ha := mul_self_nonneg a
    have hb := mul_self_nonneg b
    exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩
  pyth := fun a b => ⟨Real.sqrt (a * a + b * b), by
    show Real.sqrt (a * a + b * b) * Real.sqrt (a * a + b * b) = a * a + b * b
    exact Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))⟩

/-- A source exists on the complex affine plane, with the plane's own polarity as incidence. -/
theorem complex_source :
    ∃ K : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → Prop, OrbitSource K pe pf po ∧ Equivalent Q (Links K) :=
  model_source ℂ

theorem complex_chart :
    ∃ K : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → Prop,
      IntrinsicChart K pe pf po ∧ PointLogic K ∧ Equivalent Q (Links K) :=
  model_chart ℂ

theorem complex_whole : WholeComparison (Dual (Q : ℂ × ℂ → ℂ × ℂ → Prop) pe true) :=
  model_whole ℂ

/-- The same conditions hold on the real plane, so they do not by themselves select ℂ. -/
theorem real_source :
    ∃ K : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → Prop, OrbitSource K pe pf po ∧ Equivalent Q (Links K) :=
  model_source ℝ

/-- The complex incidence is the stated polarity: `1 + x₁ ȳ₁ + x₂ ȳ₂ = 0`. -/
theorem complex_incidence (x y : ℂ × ℂ) :
    Q x y ↔ 1 + x.1 * (starRingEnd ℂ) y.1 + x.2 * (starRingEnd ℂ) y.2 = 0 := by
  show x.1 * (starRingEnd ℂ) y.1 + x.2 * (starRingEnd ℂ) y.2 = -1 ↔ _
  constructor <;> intro k <;> linear_combination k

#print axioms complex_source
#print axioms complex_chart
#print axioms complex_whole
#print axioms real_source
#print axioms complex_incidence
end Concise.ClaudeModel.Comparison
