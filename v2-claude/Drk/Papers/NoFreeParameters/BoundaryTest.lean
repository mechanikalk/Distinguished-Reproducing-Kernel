import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-!
Auxiliary boundary tests for C5–C6, independent of C7.

The complex hyperbolic n-ball has horizontal model E = C^(n-1) and
Heisenberg boundary algebra E × R. We check the algebra on any complex
inner product space, so no horizontal dimension is fixed in advance.

These results cover only the complex row of the paper's rank-one table.
They do not construct an intrinsically generated whole-state closure
operator, and they do not compute the CR count `n − 1`.
-/

noncomputable section

namespace Drk.FPL.BoundaryTest

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Choice of overall sign/scale is a stated boundary-coordinate convention. -/
def omega (x y : E) : ℝ := 2 * (inner ℂ x y).im

def bracket (a b : E × ℝ) : E × ℝ := (0, omega a.1 b.1)

def IsCentral (a : E × ℝ) : Prop := ∀ b, bracket a b = 0

def rotate (U : E ≃ₗᵢ[ℂ] E) (a : E × ℝ) : E × ℝ := (U a.1, a.2)

theorem omega_unitary_invariant (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    omega (U x) (U y) = omega x y := by
  simp only [omega, U.inner_map_map]

theorem bracket_unitary_equivariant (U : E ≃ₗᵢ[ℂ] E) (a b : E × ℝ) :
    bracket (rotate U a) (rotate U b) = rotate U (bracket a b) := by
  simp [bracket, rotate, omega_unitary_invariant]

theorem vertical_axis_fixed (U : E ≃ₗᵢ[ℂ] E) (t : ℝ) :
    rotate U (0, t) = (0, t) := by
  simp [rotate]

/-- Canonicity of the center holds for every bracket-preserving additive equivalence,
not merely for the unitary subgroup already tested above. -/
theorem center_preserved_by_bracket_equiv (A : (E × ℝ) ≃+ (E × ℝ))
    (hA : ∀ a b, A (bracket a b) = bracket (A a) (A b))
    {a : E × ℝ} (ha : IsCentral a) : IsCentral (A a) := by
  intro b
  calc
    bracket (A a) b = A (bracket a (A.symm b)) := by rw [hA, A.apply_symm_apply]
    _ = 0 := by rw [ha, A.map_zero]

theorem omega_mul_I_self (x : E) : omega x (Complex.I • x) = 2 * ‖x‖ ^ 2 := by
  simp only [omega, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- The entire center is the one real vertical axis, in every horizontal dimension. -/
theorem central_iff_horizontal_zero (a : E × ℝ) : IsCentral a ↔ a.1 = 0 := by
  constructor
  · intro h
    have hcoord := congrArg Prod.snd (h (Complex.I • a.1, 0))
    change omega a.1 (Complex.I • a.1) = 0 at hcoord
    rw [omega_mul_I_self] at hcoord
    have hn : ‖a.1‖ = 0 := by nlinarith [norm_nonneg a.1]
    exact norm_eq_zero.mp hn
  · intro h b
    simp [bracket, omega, h]

omit [InnerProductSpace ℂ E] in
theorem vertical_axis_nonzero : (0, (1 : ℝ)) ≠ (0 : E × ℝ) := by
  intro h
  have := congrArg Prod.snd h
  norm_num at this

end Drk.FPL.BoundaryTest
