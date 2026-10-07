import SelbergZeta.InvariantKernel
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The point-pair variable and height-power eigenfunctions from Selberg (1956), p. 72.
The Laplacian here is the displayed coordinate differential expression. Its closed
self-adjoint realization on an automorphic L² space is not constructed here.
-/

noncomputable section

open UpperHalfPlane Filter Topology

namespace SelbergZeta

def pointPairVariable (z w : ℍ) : ℝ := ‖(z : ℂ) - w‖ ^ 2 / (z.im * w.im)

theorem pointPairVariable_eq_cosh (z w : ℍ) :
    pointPairVariable z w = 2 * (Real.cosh (dist z w) - 1) := by
  rw [UpperHalfPlane.cosh_dist, pointPairVariable, dist_eq_norm]
  field_simp
  ring

theorem pointPairVariable_invariant (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z w : ℍ) :
    pointPairVariable (g • z) (g • w) = pointPairVariable z w := by
  simp only [pointPairVariable_eq_cosh, dist_smul]

theorem radialKernel_invariant (Φ : ℝ → ℂ) :
    IsPointPairInvariant (G := Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (fun z w : ℍ ↦ Φ (pointPairVariable z w)) := by
  intro g z w
  simp only [pointPairVariable_invariant]

def heightPower (s : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ s

theorem hasDerivAt_heightPower (s : ℂ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (heightPower s) (s * heightPower (s - 1) y) y := by
  change HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y
  by_cases hs : s = 0
  · subst s
    simpa only [Complex.cpow_zero, zero_mul] using hasDerivAt_const y (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hy hs

theorem deriv_heightPower (s : ℂ) {y : ℝ} (hy : y ≠ 0) :
    deriv (heightPower s) y = s * heightPower (s - 1) y :=
  (hasDerivAt_heightPower s hy).deriv

theorem deriv_twice_heightPower (s : ℂ) {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv (heightPower s)) y = s * (s - 1) * heightPower (s - 2) y := by
  have he : deriv (heightPower s) =ᶠ[𝓝 y] (fun t ↦ s * heightPower (s - 1) t) := by
    filter_upwards [eventually_ne_nhds hy] with t ht using deriv_heightPower s ht
  rw [he.deriv_eq, ((hasDerivAt_heightPower (s - 1) hy).const_mul s).deriv]
  rw [show s - 1 - 1 = s - 2 by ring]
  ring

/-- The sign convention in the original paper is `y² (∂ₓ² + ∂ᵧ²)`. -/
def hyperbolicLaplacian (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (y : ℂ) ^ 2 *
    (deriv (fun u ↦ deriv (fun v ↦ F v y) u) x + deriv (deriv (F x)) y)

theorem heightPower_eigenfunction (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    hyperbolicLaplacian (fun _ v ↦ heightPower s v) x y =
      -s * (1 - s) * heightPower s y := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hp : (y : ℂ) ^ 2 * heightPower (s - 2) y = heightPower s y := by
    unfold heightPower
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hyc]
    congr 1
    ring
  unfold hyperbolicLaplacian
  simp only [deriv_const, deriv_twice_heightPower s hy.ne', zero_add]
  calc
    (y : ℂ) ^ 2 * (s * (s - 1) * heightPower (s - 2) y)
        = s * (s - 1) * ((y : ℂ) ^ 2 * heightPower (s - 2) y) := by ring
    _ = -s * (1 - s) * heightPower s y := by rw [hp]; ring

end SelbergZeta
