-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
The real Levi layer calculated from the maintained Hermitian pairing.

The horizontal vector fields are the complex-orthogonal projections of
constant coordinate vectors onto the horizontal spaces of the unit sphere.
Their real directional derivatives calculate the bracket, with convention
DY[X] - DX[Y]. For alpha_q(v) = Im(overlap v q), the coefficient obtained is
-2 Im(overlap y x). No bracket formula or rank-one layer is a definition.

All coordinates here are complex, in arbitrary finite dimension. This local
calculation does not select the ambient field or identify every abstract DRK
response with this layer. Equality of the generated layer and the vertical
line requires a unit horizontal witness; it is not asserted when the
horizontal space vanishes. The formal objects are ambient extensions and
their directional bracket; a manifold-level restriction theorem is not used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.BoundaryLeviLayer

open KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

variable {n : Type*} [Fintype n]

private theorem overlap_smul_left (a : ℂ) (x z : n → ℂ) :
    overlap (a • x) z = a * overlap x z := by
  simp [overlap, Finset.mul_sum, mul_assoc]

private theorem overlap_sub_left (x y z : n → ℂ) :
    overlap (x - y) z = overlap x z - overlap y z := by
  simp [overlap, sub_mul, Finset.sum_sub_distrib]

private theorem overlap_swap (x y : n → ℂ) :
    overlap x y = star (overlap y x) := by
  simp [overlap, star_sum, mul_comm]

private theorem overlap_unit {x : n → ℂ}
    (hx : ∑ i, Complex.normSq (x i) = 1) : overlap x x = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hx
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

/-- Ambient extensions of the sphere's projected constant horizontal fields. -/
-- Review role: SUPPORT | BoundaryLeviLayer.horizontalField
def horizontalField (x z : n → ℂ) : n → ℂ :=
  x - overlap x z • z

/-- On the unit sphere this projection is complex-orthogonal, hence horizontal. -/
-- Review role: BRIDGE | BoundaryLeviLayer.horizontalField_horizontal
theorem horizontalField_horizontal (x z : n → ℂ)
    (hz : ∑ i, Complex.normSq (z i) = 1) :
    overlap (horizontalField x z) z = 0 := by
  rw [horizontalField, overlap_sub_left, overlap_smul_left, overlap_unit hz]
  simp

/-- At a point where its label is horizontal, the field has that label as its value. -/
-- Review role: SUPPORT | BoundaryLeviLayer.horizontalField_at_horizontal
theorem horizontalField_at_horizontal (q x : n → ℂ) (hx : overlap x q = 0) :
    horizontalField x q = x := by simp [horizontalField, hx]

/-- Differentiate the actual projected field along an ambient real tangent line.
The tangent line need not stay on the sphere: it computes the derivative of
the ambient extension whose restriction is horizontal on the sphere. -/
-- Review role: BRIDGE | BoundaryLeviLayer.horizontalField_directional_derivative
theorem horizontalField_directional_derivative (q x y : n → ℂ)
    (hy : overlap y q = 0) :
    HasDerivAt (fun t : ℝ => horizontalField y (q + t • x))
      (-(overlap y x • q)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hv : HasDerivAt (fun t : ℝ => q + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add q
  have hprod := (ht.mul_const (overlap y x)).smul hv
  have hd := (hasDerivAt_const (0 : ℝ) y).sub hprod
  simpa only [horizontalField, overlap_add_right, overlap_real_smul_right, hy,
    zero_add, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_zero, zero_mul, zero_smul,
    add_zero, one_mul, zero_sub] using hd

/-- The bracket uses derivatives in the actual field-value directions.
Its vertical coefficient is calculated below, not imposed here. -/
-- Review role: SUPPORT | BoundaryLeviLayer.leviBracket
def leviBracket (q x y : n → ℂ) : n → ℂ :=
  deriv (fun t : ℝ => horizontalField y (q + t • horizontalField x q)) 0 -
    deriv (fun t : ℝ => horizontalField x (q + t • horizontalField y q)) 0

/-- The real vertical line at the same base point. -/
-- Review role: SUPPORT | BoundaryLeviLayer.verticalLine
def verticalLine (q : n → ℂ) : Submodule ℝ (n → ℂ) :=
  Submodule.span ℝ {Complex.I • q}

/-- The calculated Levi bracket for horizontal labels, with its sign retained. -/
-- Review role: MAIN | BoundaryLeviLayer.leviBracket_formula
theorem leviBracket_formula (q x y : n → ℂ)
    (hx : overlap x q = 0) (hy : overlap y q = 0) :
    leviBracket q x y = -(2 * (overlap y x).im) • (Complex.I • q) := by
  rw [leviBracket, horizontalField_at_horizontal q x hx,
    horizontalField_at_horizontal q y hy,
    (horizontalField_directional_derivative q x y hy).deriv,
    (horizontalField_directional_derivative q y x hx).deriv,
    overlap_swap x y]
  have hc : -(overlap y x) + star (overlap y x) =
      (-(2 * (overlap y x).im) : ℝ) • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
    ring
  calc
    -(overlap y x • q) - -(star (overlap y x) • q) =
        (-(overlap y x) + star (overlap y x)) • q := by
      simp [add_smul, neg_smul, sub_neg_eq_add]
    _ = _ := by rw [hc, smul_assoc]

/-- The generated second layer is the real span of actual horizontal-field brackets. -/
-- Review role: SUPPORT | BoundaryLeviLayer.generatedLayer
def generatedLayer (q : n → ℂ) : Submodule ℝ (n → ℂ) :=
  Submodule.span ℝ {v | ∃ x y : n → ℂ,
    overlap x q = 0 ∧ overlap y q = 0 ∧ v = leviBracket q x y}

/-- Every bracket belongs to the vertical line by the derivative calculation. -/
-- Review role: BRIDGE | BoundaryLeviLayer.generatedLayer_le_verticalLine
theorem generatedLayer_le_verticalLine (q : n → ℂ) :
    generatedLayer q ≤ verticalLine q := by
  apply Submodule.span_le.mpr
  rintro v ⟨x, y, hx, hy, rfl⟩
  exact Submodule.mem_span_singleton.mpr
    ⟨-(2 * (overlap y x).im), (leviBracket_formula q x y hx hy).symm⟩

/-- When the horizontal space vanishes, the bracket-generated layer vanishes
even if the vertical line is nonzero. -/
-- Review role: BRIDGE | BoundaryLeviLayer.generatedLayer_eq_bot_of_horizontal_zero
theorem generatedLayer_eq_bot_of_horizontal_zero (q : n → ℂ)
    (hzero : ∀ x : n → ℂ, overlap x q = 0 → x = 0) :
    generatedLayer q = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro v ⟨x, y, hx, hy, rfl⟩
  rw [leviBracket_formula q x y hx hy, hzero x hx, hzero y hy]
  simp

/-- A unit horizontal label and its imaginary multiple produce a nonzero
vertical coefficient; no rank or surjectivity premise is supplied. -/
-- Review role: BRIDGE | BoundaryLeviLayer.leviBracket_unit_horizontal
theorem leviBracket_unit_horizontal (q x : n → ℂ)
    (hx : overlap x q = 0) (hunit : ∑ i, Complex.normSq (x i) = 1) :
    leviBracket q x (Complex.I • x) = (-2 : ℝ) • (Complex.I • q) := by
  have hy : overlap (Complex.I • x) q = 0 := by rw [overlap_smul_left, hx, mul_zero]
  rw [leviBracket_formula q x (Complex.I • x) hx hy,
    overlap_smul_left, overlap_unit hunit, mul_one]
  simp

/-- A unit horizontal witness makes the actual bracket span the full vertical line. -/
-- Review role: MAIN | BoundaryLeviLayer.generatedLayer_eq_verticalLine
theorem generatedLayer_eq_verticalLine (q x : n → ℂ)
    (hx : overlap x q = 0) (hunit : ∑ i, Complex.normSq (x i) = 1) :
    generatedLayer q = verticalLine q := by
  apply le_antisymm (generatedLayer_le_verticalLine q)
  apply Submodule.span_le.mpr
  intro v hv
  have hvq : v = Complex.I • q := Set.mem_singleton_iff.mp hv
  rw [hvq]
  have hy : overlap (Complex.I • x) q = 0 := by rw [overlap_smul_left, hx, mul_zero]
  have hb : leviBracket q x (Complex.I • x) ∈ generatedLayer q :=
    Submodule.subset_span ⟨x, Complex.I • x, hx, hy, rfl⟩
  have hs := (generatedLayer q).smul_mem (-1 / 2 : ℝ) hb
  rw [leviBracket_unit_horizontal q x hx hunit, smul_smul] at hs
  norm_num at hs
  exact hs

/-- The computed layer is a real line when the base point is nonzero and a
unit horizontal witness exists. -/
-- Review role: BRIDGE | BoundaryLeviLayer.generatedLayer_rank_one
theorem generatedLayer_rank_one (q x : n → ℂ) (hq : q ≠ 0)
    (hx : overlap x q = 0) (hunit : ∑ i, Complex.normSq (x i) = 1) :
    Module.finrank ℝ (generatedLayer q) = 1 := by
  rw [generatedLayer_eq_verticalLine q x hx hunit]
  exact finrank_span_singleton (smul_ne_zero Complex.I_ne_zero hq)

end Drk.FPL.BoundaryLeviLayer
