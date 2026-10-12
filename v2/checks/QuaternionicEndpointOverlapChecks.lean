import Drk.Papers.NoFreeParameters.QuaternionicEndpointOverlap

/-! The same two kernels have distinct normalized radial metrics despite
cubic diagonals. These are exact comparisons, not candidate classification. -/

noncomputable section
open Drk.FPL Quaternion Drk.FPL.QuaternionicRadialGaugeAudit
open Drk.FPL.QuaternionicEndpointOverlap
open scoped Quaternion

-- Both origin overlaps are normalized to one.
example : normalizedOverlap gaugedKernel (0 : ℍ) 0 = 1 ∧
    normalizedOverlap QuaternionicHardyEndpoint.kernel (0 : ℍ) 0 = 1 := by
  simpa using origin_overlaps 0

-- A non-real interior probe: the comparison does not discard its imaginary part.
example : normalizedOverlap gaugedKernel 0 (⟨0, 1/2, 0, 0⟩ : ℍ) = 4/5 ∧
    normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (⟨0, 1/2, 0, 0⟩ : ℍ) = 27/64 := by
  have h := origin_overlaps (⟨0, 1/2, 0, 0⟩ : ℍ)
  norm_num [normSq_def'] at h ⊢
  exact h

-- Cubic diagonals alone do not determine the normalized overlap.
example (q : ℍ) :
    gaugedKernel q q = (((1 + normSq q)^3 : ℝ) : ℍ) ∧
    QuaternionicHardyEndpoint.kernel q q = ((((1 - normSq q)^3)⁻¹ : ℝ) : ℍ) :=
  ⟨diagonal q, endpoint_diagonal q⟩

-- Both first radial responses vanish at the origin.
example (u : ℍ) :
    HasDerivAt (fun t : ℝ => normalizedOverlap gaugedKernel 0 (t • u)) 0 0 ∧
    HasDerivAt (fun t : ℝ => normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (t • u)) 0 0 := by
  constructor
  · simpa using compact_radial_derivative u 0
  · simpa using endpoint_radial_derivative u 0

-- The second responses distinguish degree one from degree three.
example :
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap gaugedKernel 0 (r • (1 : ℍ))) t) (-2) 0 ∧
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (r • (1 : ℍ))) t) (-6) 0 := by
  simpa using radial_second_derivatives 1

-- No response appears when the tested direction is zero.
example :
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap gaugedKernel 0 (r • (0 : ℍ))) t) 0 0 ∧
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (r • (0 : ℍ))) t) 0 0 := by
  simpa using radial_second_derivatives 0

-- Even independent sign-changing/non-unit real gauges retain the strict defect.
example (q : ℍ) (hq : q ≠ 0) (hb : normSq q < 1) :
    normalizedOverlap (fun x y : ℍ => (9 : ℝ) • QuaternionicHardyEndpoint.kernel x y) 0 q <
      normalizedOverlap (fun x y : ℍ => (4 : ℝ) • gaugedKernel x y) 0 q := by
  have h := real_gauges_preserve_mismatch q hq hb (fun _ => -2) (fun _ => 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- At the singular boundary, totalized inverse gives zero; it is not an
-- assertion that the endpoint has an actual boundary diagonal evaluation.
example : normalizedOverlap QuaternionicHardyEndpoint.kernel (0 : ℍ) 1 = 0 := by
  simpa using (origin_overlaps 1).2

#print axioms endpoint_diagonal
#print axioms origin_overlaps
#print axioms compact_radial_derivative
#print axioms endpoint_radial_derivative
#print axioms radial_second_derivatives
#print axioms origin_overlap_strict
#print axioms real_gauges_preserve_mismatch
-- Review setup: SUPPORT | diagnostic examples and axiom reports
