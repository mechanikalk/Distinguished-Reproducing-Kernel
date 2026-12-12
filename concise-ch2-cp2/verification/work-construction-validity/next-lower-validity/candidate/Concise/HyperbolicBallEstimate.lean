import Concise.HyperbolicMetric

/-! A finite-coordinate estimate toward natural topology compatibility.
This file proves an estimate; it does not assume or assert equality of topologies. -/
noncomputable section
namespace Concise.HyperbolicBallEstimate
open HermitianCycles HyperbolicPositiveCone HyperbolicTriangle HyperbolicMetric

def coordinateGap (u v : Affine) : ℝ :=
  tailEnergy (affineLift v - affineLift u)

/-- The exact positive remainder behind the metric-to-coordinate estimate. -/
theorem affine_pair_remainder (u v : Affine) :
    Complex.normSq (signedHermitian false (affineLift u) (affineLift v)) -
        energy (affineLift u) * energy (affineLift v) =
      energy (affineLift u) * coordinateGap u v +
        Complex.normSq (tailPair (affineLift u) (affineLift v - affineLift u)) := by
  simp [signedHermitian, affineLift, energy, tailEnergy, tailPair, coordinateGap,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem affine_energy_le_one (v : Affine) : energy (affineLift v) ≤ 1 := by
  have hn := tailEnergy_nonneg (affineLift v)
  have he : energy (affineLift v) = 1 - tailEnergy (affineLift v) := by
    simp [energy, affineLift]
  rw [he]
  linarith

theorem coordinateGap_nonneg (u v : Affine) : 0 ≤ coordinateGap u v :=
  tailEnergy_nonneg _

/-- A global estimate on the source ball. It gives coordinate convergence
from convergence of the constructed hyperbolic distance. -/
theorem coordinateGap_le_pair_sub_one (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1) :
    coordinateGap u v ≤ realPair (affineLift u) (affineLift v) - 1 := by
  have hA := (positive_affineLift_iff u).mpr hu
  have hB := (positive_affineLift_iff v).mpr hv
  have hB1 := affine_energy_le_one v
  have hg := coordinateGap_nonneg u v
  have hid := affine_pair_remainder u v
  have hn := Complex.normSq_nonneg (tailPair (affineLift u) (affineLift v - affineLift u))
  have hscaled : coordinateGap u v * (energy (affineLift u) * energy (affineLift v)) ≤
      energy (affineLift u) * coordinateGap u v := by
    calc
      _ = energy (affineLift u) * (coordinateGap u v * energy (affineLift v)) := by ring
      _ ≤ energy (affineLift u) * coordinateGap u v :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hB1) hA.le
  have hnum : (coordinateGap u v + 1) *
      (energy (affineLift u) * energy (affineLift v)) ≤
        Complex.normSq (signedHermitian false (affineLift u) (affineLift v)) := by
    nlinarith
  have hquot := (le_div_iff₀ (mul_pos hA hB)).mpr hnum
  change coordinateGap u v ≤
    Complex.normSq (signedHermitian false (affineLift u) (affineLift v)) /
      (energy (affineLift u) * energy (affineLift v)) - 1
  linarith

theorem coordinate_norm_le_sqrt_gap (u v : Affine) :
    ‖v - u‖ ≤ Real.sqrt (coordinateGap u v) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have hc : Complex.normSq (v i - u i) ≤ coordinateGap u v := by
    fin_cases i
    · exact le_add_of_nonneg_right (Complex.normSq_nonneg (v 1 - u 1))
    · exact le_add_of_nonneg_left (Complex.normSq_nonneg (v 0 - u 0))
  rw [Complex.normSq_eq_norm_sq] at hc
  have hs := Real.sq_sqrt (coordinateGap_nonneg u v)
  change ‖v i - u i‖ ≤ _
  nlinarith [Real.sqrt_nonneg (coordinateGap u v), norm_nonneg (v i - u i)]

/-- Uniform coordinate control by the actual constructed positive-ray metric.
No equivalence of topologies is a premise. -/
theorem coordinate_norm_le_sinh_distance (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1) :
    ‖v - u‖ ≤ Real.sinh (distance (affinePoint u hu) (affinePoint v hv) / 2) := by
  have hg := coordinateGap_le_pair_sub_one u v hu hv
  have hnorm := coordinate_norm_le_sqrt_gap u v
  have hsqrt := Real.sq_sqrt (coordinateGap_nonneg u v)
  have hread := affine_cosh_readout u v hu hv
  rw [pairEta_eq_realPair, Complex.ofReal_re] at hread
  have hsinh := Real.sinh_sq (distance (affinePoint u hu) (affinePoint v hv) / 2)
  rw [hread] at hsinh
  have hn : 0 ≤ Real.sinh (distance (affinePoint u hu) (affinePoint v hv) / 2) :=
    Real.sinh_nonneg_iff.mpr (div_nonneg (distance_nonneg _ _) (by norm_num))
  nlinarith [norm_nonneg (v - u), Real.sqrt_nonneg (coordinateGap u v)]

end Concise.HyperbolicBallEstimate
