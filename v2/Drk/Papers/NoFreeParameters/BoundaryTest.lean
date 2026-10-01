-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-!
Auxiliary boundary tests for C5–C6, independent of C7.

The complex hyperbolic n-ball has horizontal model E = C^(n-1) and
Heisenberg boundary algebra E × R. We check the algebra on any complex
inner product space, so no horizontal dimension is fixed in advance.

These results do not construct an intrinsically generated whole-state
closure operator. They are not a model of the full C1–C6 conjunction.
The separately imported Exhaustion module handles the active C7 hypothesis.
-/

noncomputable section

namespace Drk.FPL.BoundaryTest

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Choice of overall sign/scale is a stated boundary-coordinate convention. -/
-- Review role: SUPPORT | BoundaryTest.omega
def omega (x y : E) : ℝ := 2 * (inner ℂ x y).im

-- Review role: SUPPORT | BoundaryTest.bracket
def bracket (a b : E × ℝ) : E × ℝ := (0, omega a.1 b.1)

-- Review role: SUPPORT | BoundaryTest.IsCentral
def IsCentral (a : E × ℝ) : Prop := ∀ b, bracket a b = 0

-- Review role: SUPPORT | BoundaryTest.rotate
def rotate (U : E ≃ₗᵢ[ℂ] E) (a : E × ℝ) : E × ℝ := (U a.1, a.2)

-- Review role: SUPPORT | BoundaryTest.omega_unitary_invariant
theorem omega_unitary_invariant (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    omega (U x) (U y) = omega x y := by
  simp only [omega, U.inner_map_map]

-- Review role: SUPPORT | BoundaryTest.bracket_unitary_equivariant
theorem bracket_unitary_equivariant (U : E ≃ₗᵢ[ℂ] E) (a b : E × ℝ) :
    bracket (rotate U a) (rotate U b) = rotate U (bracket a b) := by
  simp [bracket, rotate, omega_unitary_invariant]

-- Review role: SUPPORT | BoundaryTest.vertical_axis_fixed
theorem vertical_axis_fixed (U : E ≃ₗᵢ[ℂ] E) (t : ℝ) :
    rotate U (0, t) = (0, t) := by
  simp [rotate]

/-- Canonicity of the center holds for every bracket-preserving additive equivalence,
not merely for the unitary subgroup already tested above. -/
-- Review role: SUPPORT | BoundaryTest.center_preserved_by_bracket_equiv
theorem center_preserved_by_bracket_equiv (A : (E × ℝ) ≃+ (E × ℝ))
    (hA : ∀ a b, A (bracket a b) = bracket (A a) (A b))
    {a : E × ℝ} (ha : IsCentral a) : IsCentral (A a) := by
  intro b
  calc
    bracket (A a) b = A (bracket a (A.symm b)) := by rw [hA, A.apply_symm_apply]
    _ = 0 := by rw [ha, A.map_zero]

-- Review role: SUPPORT | BoundaryTest.omega_mul_I_self
theorem omega_mul_I_self (x : E) : omega x (Complex.I • x) = 2 * ‖x‖ ^ 2 := by
  simp only [omega, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- The entire center is the one real vertical axis, in every horizontal dimension. -/
-- Review role: DIAGNOSTIC | BoundaryTest.central_iff_horizontal_zero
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
-- Review role: SUPPORT | BoundaryTest.vertical_axis_nonzero
theorem vertical_axis_nonzero : (0, (1 : ℝ)) ≠ (0 : E × ℝ) := by
  intro h
  have := congrArg Prod.snd h
  norm_num at this

-- Review role: SUPPORT | BoundaryTest.phase_square
theorem phase_square (x : E) : Complex.I • (Complex.I • x) = -x := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

omit [InnerProductSpace ℂ E] in
/-- Even invariance under the single unitary -I kills a linear horizontal-to-real readout.
This does not rule out bilinear contact brackets or state-dependent maps. -/
-- Review role: DIAGNOSTIC | BoundaryTest.invariant_real_linear_readout_zero
theorem invariant_real_linear_readout_zero
    [NormedSpace ℝ E] (f : E →ₗ[ℝ] ℝ)
    (hinv : ∀ x, f (-x) = f x) : f = 0 := by
  ext x
  have h := hinv x
  rw [map_neg] at h
  change f x = 0
  linarith

-- Review role: SUPPORT | BoundaryTest.Horizontal
abbrev Horizontal (m : ℕ) := EuclideanSpace ℂ (Fin m)

-- Review role: DIAGNOSTIC | BoundaryTest.horizontal_complex_dimension
theorem horizontal_complex_dimension (m : ℕ) :
    Module.finrank ℂ (Horizontal m) = m := by
  simp [Horizontal]

/-- The same intrinsic-center calculation applies to C^2, the CH^3 boundary horizontal model. -/
-- Review role: DIAGNOSTIC | BoundaryTest.ch3_center_test
theorem ch3_center_test :
    (∀ a : Horizontal 2 × ℝ, IsCentral a ↔ a.1 = 0) ∧
      Module.finrank ℂ (Horizontal 2) = 2 :=
  ⟨central_iff_horizontal_zero, horizontal_complex_dimension 2⟩

end Drk.FPL.BoundaryTest
