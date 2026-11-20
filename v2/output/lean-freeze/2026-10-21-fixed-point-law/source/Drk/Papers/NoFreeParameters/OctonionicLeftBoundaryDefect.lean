-- Review setup: SUPPORT | unnamed instances and finite probes; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicScalarJetTransport
import Drk.Papers.NoFreeParameters.OctonionicRelativePrimitive

/-!
The full boundary-bracket test for the specified octonionic LEFT phase
generator. A primitive contraction alone is not a boundary transport law.
For A_z x = (0,z) x, evaluation on (1,v) forces any vertical generator B
in the infinitesimal bracket-transport equation to vanish. Seven explicit
Fano-coordinate probes then force z = 0. Thus no nonzero member of this
left-multiplication family generates a covariant boundary-bracket flow.

This is an obstruction to this calculated family, not an identification of
every Cayley reproductive action with left multiplication. All products keep
their parentheses; no associative octonion algebra is assumed.
-/

noncomputable section
set_option maxRecDepth 2048
namespace Drk.FPL.OctonionicLeftBoundaryDefect

open OctonionicBoundaryObstruction

/-- The infinitesimal change of the same ordered boundary bracket. -/
-- Review role: SUPPORT | OctonionicLeftBoundaryDefect.defect
def defect (z : Vertical) (x y : Horizontal) : Vertical :=
  beta (octMul (0, z) x) y + beta x (octMul (0, z) y)

/-- All vertical directions are already reached by the pairs (1,v). -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.defect_one_pure
theorem defect_one_pure (z v : Vertical) : defect z (1, 0) (0, v) = 0 := by
  funext i
  fin_cases i <;>
    simp [defect, beta, octMul, octConj, gram, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Consequently a vertical action compatible with all brackets must vanish. -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.vertical_generator_zero
theorem vertical_generator_zero (z : Vertical) (B : Vertical →ₗ[ℝ] Vertical)
    (htransport : ∀ x y, defect z x y = B (beta x y)) : B = 0 := by
  apply LinearMap.ext
  intro v
  have h := htransport (1, 0) (0, v)
  simpa only [defect_one_pure, beta_one_pure, LinearMap.zero_apply] using h.symm

/-- An imaginary coordinate direction in the actual eight-real-dimensional carrier. -/
-- Review role: SUPPORT | OctonionicLeftBoundaryDefect.axis
def axis (i : Fin 7) : Horizontal := (0, Pi.single i 1)

private def probeX : Fin 7 → Fin 7 := ![1, 0, 0, 0, 0, 0, 0]
private def probeY : Fin 7 → Fin 7 := ![2, 2, 1, 2, 1, 1, 1]
private def probeCoordinate : Fin 7 → Fin 7 := ![5, 5, 5, 4, 6, 2, 4]
private def probeCoefficient : Fin 7 → ℝ := ![2, -2, 2, -2, -2, -2, 2]

set_option maxHeartbeats 400000 in
private theorem probe_identity (z : Vertical) (i : Fin 7) :
    defect z (axis (probeX i)) (axis (probeY i)) (probeCoordinate i) =
      probeCoefficient i * z i := by
  fin_cases i <;>
    dsimp [defect, axis, probeX, probeY, probeCoordinate, probeCoefficient,
      beta, octMul, octConj, gram, cross, Pi.single_apply] <;>
    simp [Fin.sum_univ_succ] <;> ring

/-- The full bracket defect detects every nonzero primitive coefficient. -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.coefficient_zero_of_defect_zero
theorem coefficient_zero_of_defect_zero (z : Vertical)
    (hzero : ∀ x y, defect z x y = 0) : z = 0 := by
  funext i
  have h := congrFun (hzero (axis (probeX i)) (axis (probeY i))) (probeCoordinate i)
  rw [probe_identity] at h
  have hc : probeCoefficient i ≠ 0 := by
    fin_cases i <;> norm_num [probeCoefficient]
  exact (mul_eq_zero.mp h).resolve_left hc

/-- The only left phase generator admitting any linear vertical transport is zero. -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.zero_of_bracket_transport
theorem zero_of_bracket_transport (z : Vertical) (B : Vertical →ₗ[ℝ] Vertical)
    (htransport : ∀ x y, defect z x y = B (beta x y)) : z = 0 := by
  have hB := vertical_generator_zero z B htransport
  apply coefficient_zero_of_defect_zero z
  intro x y
  simpa only [hB, LinearMap.zero_apply] using htransport x y

/-- A unit primitive coefficient cannot supply the full boundary transport law. -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.no_unit_bracket_transport
theorem no_unit_bracket_transport (z : Vertical) (hz : gram z z = 1)
    (B : Vertical →ₗ[ℝ] Vertical)
    (htransport : ∀ x y, defect z x y = B (beta x y)) : False := by
  have hzero := zero_of_bracket_transport z B htransport
  subst z
  norm_num [gram] at hz

/-- The obstruction consumes the derivatives of the calculated relative
family itself, with no separate identification of its generator. -/
-- Review role: MAIN | OctonionicLeftBoundaryDefect.no_relative_bracket_transport
theorem no_relative_bracket_transport (z : Vertical) (hz : gram z z = 1)
    (a : ℝ) (B : Vertical →ₗ[ℝ] Vertical)
    (htransport : ∀ x y,
      beta (deriv (fun t => OctonionicRelativePrimitive.relative z a t x) 0) y +
        beta x (deriv (fun t => OctonionicRelativePrimitive.relative z a t y) 0) =
          B (beta x y)) : False := by
  apply no_unit_bracket_transport z hz B
  intro x y
  simpa only [(OctonionicRelativePrimitive.relative_hasDerivAt z hz a x).deriv,
    (OctonionicRelativePrimitive.relative_hasDerivAt z hz a y).deriv,
    OctonionicRelativePrimitive.leftGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    defect] using htransport x y

/-- One explicit nonzero defect, independent of the abstract exclusion wrapper. -/
-- Review role: DIAGNOSTIC | OctonionicLeftBoundaryDefect.coordinate_defect
theorem coordinate_defect :
    defect (Pi.single 0 1) (axis 1) (axis 2) =
      (2 : ℝ) • (Pi.single 5 1 : Vertical) := by
  funext i
  fin_cases i <;>
    dsimp [defect, axis, beta, octMul, octConj, gram, cross, Pi.single_apply] <;>
    norm_num [Fin.sum_univ_succ, Pi.single_apply, Matrix.vecHead, Matrix.vecTail] <;>
    norm_num [Fin.ext_iff]

end Drk.FPL.OctonionicLeftBoundaryDefect
