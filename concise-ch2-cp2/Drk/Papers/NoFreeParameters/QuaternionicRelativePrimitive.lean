-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicPairReturn
import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The relative-family calculation for the SAME full quaternionic tangent pair
u=(1,0), v=(0,-a). Its right scalar correction is calculated to be zero.
For unit a the return is Q_a(x)=(-star(a)x_1,a x_0), with inverse -Q_a.
Comparing Q_b with Q_a gives (star(b)a x_0,b star(a)x_1).

The unit-quaternion curve b(t)=(cos t+sin t z)a, for pure unit z, has moving
output derivative (0,z a). Its actual relative horizontal derivative is LEFT
multiplication by -star(a)z a. Contracting the existing ordered boundary
bracket Im(star(x)y) over ALL FOUR real horizontal directions gives zero.
The nonzero right-generator contraction 4 Im(z) is a different operator.

Thus this specified quaternionic pair family has nonzero moving output but
zero primitive trace. Neither a nonzero primitive response nor descent of a
selected primitive direction follows by copying the complex two-direction
calculation. No scalar line or fixed z is declared canonical. The phase
curve is specified here, not derived from an arbitrary reproductive datum;
the same full pair returns the specified inverse kernel exactly. This is the
Hardy-endpoint order star(q_i)p_i, not the opposite compact-kernel order
p_i star(q_i), and no whole-state regeneration is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicRelativePrimitive
open Quaternion QuaternionicPairReturn QuaternionicGeneratorContraction
open scoped BigOperators

-- Review role: SUPPORT | QuaternionicRelativePrimitive.Vec
abbrev Vec := Fin 2 → ℍ
-- Review role: SUPPORT | QuaternionicRelativePrimitive.entering
def entering : Vec := ![1, 0]
-- Review role: SUPPORT | QuaternionicRelativePrimitive.partner
def partner (a : ℍ) : Vec := ![0, -a]
-- Review role: SUPPORT | QuaternionicRelativePrimitive.quarter
def quarter (a : ℍ) (x : Vec) : Vec :=
  tangentAction (pairOperator entering (partner a)) (pairCorrection entering (partner a)) x

/-- Both blocks are retained before the right block is calculated to vanish. -/
-- Review role: BRIDGE | QuaternionicRelativePrimitive.pair_correction_zero
theorem pair_correction_zero (a : ℍ) : pairCorrection entering (partner a) = 0 := by
  simp [pairCorrection, entering, partner, Fin.sum_univ_two]

-- Review role: MAIN | QuaternionicRelativePrimitive.quarter_formula
theorem quarter_formula (a : ℍ) (x : Vec) : quarter a x = ![-star a * x 1, a * x 0] := by
  unfold quarter
  rw [pair_correction_zero]
  funext i
  fin_cases i <;>
    simp [tangentAction, pairOperator_apply,
      pairBlock, entering, partner, rightScalar, Fin.sum_univ_two]

/-- The inverse used in the comparison is the inverse of this same pair return. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.quarter_inverse
theorem quarter_inverse (a : ℍ) (ha : normSq a = 1) (x : Vec) :
    quarter a (-quarter a x) = x ∧ -quarter a (quarter a x) = x := by
  have hleft : star a * a = 1 := by rw [star_mul_self, ha, coe_one]
  have hright : a * star a = 1 := by rw [self_mul_star, ha, coe_one]
  constructor <;> rw [quarter_formula, quarter_formula] <;>
    funext i <;> fin_cases i <;> simp [← mul_assoc, hleft, hright]

/-- Exact return of the existing inverse endpoint, with its maintained order.
No scalar projection of the quaternion-valued kernel is taken. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.inverse_kernel_return
theorem inverse_kernel_return (a : ℍ) (ha : normSq a = 1) (x y : Vec) :
    QuaternionicCoordinateRestriction.inverseKernel (quarter a x) (quarter a y) =
      QuaternionicCoordinateRestriction.inverseKernel x y := by
  have hleft (x : ℍ) : star a * (a*x) = x := by
    rw [← mul_assoc, star_mul_self, ha, coe_one, one_mul]
  have hright (x : ℍ) : a * (star a*x) = x := by
    rw [← mul_assoc, self_mul_star, ha, coe_one, one_mul]
  have hp : (∑ i, star (quarter a y i) * quarter a x i) = ∑ i, star (y i) * x i := by
    simp [quarter_formula, Fin.sum_univ_two, mul_assoc, hleft, hright, add_comm]
  simp only [QuaternionicCoordinateRestriction.inverseKernel, hp]

-- Review role: SUPPORT | QuaternionicRelativePrimitive.comparison
def comparison (a b : ℍ) (x : Vec) : Vec := quarter b (-quarter a x)

-- Review role: MAIN | QuaternionicRelativePrimitive.comparison_formula
theorem comparison_formula (a b : ℍ) (x : Vec) :
    comparison a b x = ![(star b * a) * x 0, (b * star a) * x 1] := by
  rw [comparison, quarter_formula, quarter_formula]
  funext i
  fin_cases i <;> simp [mul_assoc]

-- Review role: BRIDGE | QuaternionicRelativePrimitive.comparison_self
theorem comparison_self (a : ℍ) (ha : normSq a = 1) (x : Vec) : comparison a a x = x :=
  (quarter_inverse a ha x).1

-- Review role: SUPPORT | QuaternionicRelativePrimitive.circle
def circle (z : ℍ) (t : ℝ) : ℍ := Real.cos t • (1 : ℍ) + Real.sin t • z
-- Review role: SUPPORT | QuaternionicRelativePrimitive.phaseCurve
def phaseCurve (z a : ℍ) (t : ℝ) : ℍ := circle z t * a

-- Review role: BRIDGE | QuaternionicRelativePrimitive.circle_derivative
theorem circle_derivative (z : ℍ) : HasDerivAt (circle z) z 0 := by
  simpa [circle] using
    ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ)).add ((Real.hasDerivAt_sin 0).smul_const z)

/-- All selected pure unit directions give genuine unit-quaternion phase curves. -/
-- Review role: BRIDGE | QuaternionicRelativePrimitive.circle_unit
theorem circle_unit (z : ℍ) (hz : z.re = 0) (hn : normSq z = 1) (t : ℝ) :
    normSq (circle z t) = 1 := by
  rw [circle, normSq_add, normSq_smul, normSq_smul]
  simp [hn, hz, Quaternion.star_eq_neg.mpr hz, Quaternion.normSq_def']

-- Review role: BRIDGE | QuaternionicRelativePrimitive.phaseCurve_unit
theorem phaseCurve_unit (z a : ℍ) (hz : z.re = 0) (hn : normSq z = 1)
    (ha : normSq a = 1) (t : ℝ) : normSq (phaseCurve z a t) = 1 := by
  rw [phaseCurve, map_mul, circle_unit z hz hn, ha, mul_one]

/-- The entire specified phase family returns that SAME full-valued kernel. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.phase_inverse_kernel_return
theorem phase_inverse_kernel_return (z a : ℍ) (hz : z.re = 0) (hn : normSq z = 1)
    (ha : normSq a = 1) (t : ℝ) (x y : Vec) :
    QuaternionicCoordinateRestriction.inverseKernel
      (quarter (phaseCurve z a t) x) (quarter (phaseCurve z a t) y) =
      QuaternionicCoordinateRestriction.inverseKernel x y :=
  inverse_kernel_return _ (phaseCurve_unit z a hz hn ha t) x y

-- Review role: BRIDGE | QuaternionicRelativePrimitive.phaseCurve_zero
theorem phaseCurve_zero (z a : ℍ) : phaseCurve z a 0 = a := by simp [phaseCurve, circle]

-- Review role: BRIDGE | QuaternionicRelativePrimitive.phaseCurve_derivative
theorem phaseCurve_derivative (z a : ℍ) : HasDerivAt (phaseCurve z a) (z*a) 0 :=
  (circle_derivative z).mul_const a

/-- Differentiate the actual comparison on the full H² carrier. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.comparison_derivative
theorem comparison_derivative (z a : ℍ) (hz : z.re = 0) (ha : normSq a = 1) (x : Vec) :
    HasDerivAt (fun t => comparison a (phaseCurve z a t) x)
      ![-(star a * z * a) * x 0, z * x 1] 0 := by
  have hright : a * star a = 1 := by rw [self_mul_star, ha, coe_one]
  have hstar : HasDerivAt (fun t => star (phaseCurve z a t)) (star a * star z) 0 := by
    convert (circle_derivative (star z)).const_mul (star a) using 1
    funext t
    simp [phaseCurve, circle, star_mul, star_add, Quaternion.star_smul]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa only [comparison_formula, Matrix.cons_val_zero, star_mul,
      Quaternion.star_eq_neg.mpr hz, mul_neg, neg_mul, mul_assoc] using
      ((hstar.mul_const a).mul_const (x 0))
  · simpa only [comparison_formula, Matrix.cons_val_one, mul_assoc, hright, one_mul] using
      (((phaseCurve_derivative z a).mul_const (star a)).mul_const (x 1))

/-- The actual relative derivative on the boundary-horizontal first coordinate. -/
-- Review role: SUPPORT | QuaternionicRelativePrimitive.horizontalVelocity
def horizontalVelocity (a z x : ℍ) : ℍ :=
  deriv (fun t => (comparison a (phaseCurve z a t) ![x, 0]) 0) 0

-- Review role: MAIN | QuaternionicRelativePrimitive.horizontalVelocity_eq
theorem horizontalVelocity_eq (z a : ℍ) (hz : z.re = 0) (ha : normSq a = 1) (x : ℍ) :
    horizontalVelocity a z x = -(star a * z * a) * x := by
  exact ((hasDerivAt_pi.mp (comparison_derivative z a hz ha ![x, 0])) 0).deriv

-- Review role: SUPPORT | QuaternionicRelativePrimitive.primitiveContraction
def primitiveContraction (a z : ℍ) : QuaternionicBoundaryObstruction.Vertical :=
  ∑ i : Fin 4, beta (quaternionBasis i) (horizontalVelocity a z (quaternionBasis i))

/-- All four real horizontal directions cancel. This is the actual pair-relative
derivative, not a substituted right-multiplication generator. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.primitiveContraction_zero
theorem primitiveContraction_zero (z a : ℍ) (hz : z.re = 0) (ha : normSq a = 1) :
    primitiveContraction a z = 0 := by
  simp only [primitiveContraction, horizontalVelocity_eq z a hz ha]
  exact contraction_left (-(star a * z * a))

-- Review role: SUPPORT | QuaternionicRelativePrimitive.producedAnchor
def producedAnchor (a : ℍ) : Vec := quarter a entering

-- Review role: BRIDGE | QuaternionicRelativePrimitive.producedAnchor_formula
theorem producedAnchor_formula (a : ℍ) : producedAnchor a = ![0, a] := by
  simp [producedAnchor, quarter_formula, entering]

/-- Orthogonality to the actual produced anchor specifies its quaternionic
horizontal space. At a unit anchor it is exactly the first coordinate. -/
-- Review role: BRIDGE | QuaternionicRelativePrimitive.horizontal_at_anchor
theorem horizontal_at_anchor (a : ℍ) (ha : normSq a = 1) (x : Vec) :
    (∑ i, star (producedAnchor a i) * x i) = 0 ↔ x 1 = 0 := by
  have hane : star a ≠ 0 := by
    intro h
    have hn := congrArg normSq h
    simp [ha] at hn
  simp [producedAnchor_formula, Fin.sum_univ_two, mul_eq_zero, hane]

/-- The horizontal-coordinate bracket is the same existing boundary bracket,
with the same star order and normalization. -/
-- Review role: BRIDGE | QuaternionicRelativePrimitive.horizontal_bracket
theorem horizontal_bracket (x y : ℍ) :
    QuaternionicBoundaryObstruction.bracket (![x, 0] : Vec) ![y, 0] = beta x y := by
  simp [QuaternionicBoundaryObstruction.bracket, beta_apply, Fin.sum_univ_two]

/-- The actual produced anchor still moves, despite the zero primitive trace. -/
-- Review role: MAIN | QuaternionicRelativePrimitive.producedAnchor_derivative
theorem producedAnchor_derivative (z a : ℍ) :
    HasDerivAt (fun t => producedAnchor (phaseCurve z a t)) ![0, z*a] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [producedAnchor_formula] using hasDerivAt_const (0 : ℝ) (0 : ℍ)
  · simpa [producedAnchor_formula] using phaseCurve_derivative z a

-- Review role: MAIN | QuaternionicRelativePrimitive.producedAnchor_velocity_nonzero
theorem producedAnchor_velocity_nonzero (z a : ℍ) (hz : normSq z = 1) (ha : normSq a = 1) :
    (![0, z*a] : Vec) ≠ 0 := by
  intro h
  have hm : z*a = 0 := congrFun h 1
  have hn := congrArg normSq hm
  simp [map_mul, hz, ha] at hn

/-- The output velocities retain all three imaginary directions at the SAME
base anchor. This map does not choose a distinguished one-dimensional axis. -/
-- Review role: SUPPORT | QuaternionicRelativePrimitive.primitiveVelocity
def primitiveVelocity (a : ℍ) (z : QuaternionicBoundaryObstruction.Vertical) : Vec :=
  ![0, QuaternionicBoundaryObstruction.pure z * a]

-- Review role: MAIN | QuaternionicRelativePrimitive.primitiveVelocity_injective
theorem primitiveVelocity_injective (a : ℍ) (ha : normSq a = 1) :
    Function.Injective (primitiveVelocity a) := by
  have hane : a ≠ 0 := by
    intro he
    simp [he] at ha
  intro z w h
  have he : QuaternionicBoundaryObstruction.pure z * a =
      QuaternionicBoundaryObstruction.pure w * a := congrFun h 1
  have hp := mul_right_cancel₀ hane he
  simpa only [QuaternionicBoundaryObstruction.imaginary_pure] using
    congrArg QuaternionicBoundaryObstruction.imaginary hp

end Drk.FPL.QuaternionicRelativePrimitive
