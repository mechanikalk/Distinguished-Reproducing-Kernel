import Drk.Papers.NoFreeParameters.QuaternionicCubicOriginClassification

/-! Actual finite controls for the low-degree origin-row supplier. They retain
its value-law and polynomial hypotheses, and do not classify all H candidates. -/
noncomputable section
open Quaternion Filter Topology
open Drk.FPL.QuaternionicCubicOriginClassification

private def radialRow (c : ℝ) (q : ℍ) : ℍ := ((1 + c * normSq q : ℝ) : ℍ)

private theorem radial_isotropy (c : ℝ) : OriginIsotropy (radialRow c) := by
  intro a b q ha hb
  simp only [radialRow, map_mul, normSq_star, ha, hb, one_mul, mul_one]
  rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, Quaternion.self_mul_star, ha]
  rw [Quaternion.smul_coe, mul_one]

private theorem radial_polynomial (c t : ℝ) :
    radialRow c (t : ℍ) = axisPolynomial ![1,0,(c : ℍ),0] t := by
  unfold radialRow
  rw [Quaternion.normSq_coe]
  change ((1 + c*t^2 : ℝ) : ℍ) = 1 + t • (0 : ℍ) + t^2 • (c : ℍ) + t^3 • (0 : ℍ)
  simp only [smul_zero, add_zero]
  rw [Quaternion.smul_coe]
  simpa only [Quaternion.coe_add, Quaternion.coe_one] using
    congrArg (fun r : ℝ => (r : ℍ)) (show 1 + c * t^2 = 1 + t^2 * c by ring)

-- The constant row is not forced by covariance alone: the whole real parameter survives.
example (c : ℝ) : OriginIsotropy (radialRow c) ∧
    (∀ t : ℝ, radialRow c (t : ℍ) = axisPolynomial ![1,0,(c : ℍ),0] t) :=
  ⟨radial_isotropy c, radial_polynomial c⟩

-- A nonconstant cubic-model origin row is classified without losing its parameter.
example : (∃ c : ℝ, ∀ q : ℍ, radialRow (-1) q = ((1+c*normSq q : ℝ) : ℍ)) ∧
    radialRow (-1) 1 ≠ 1 := by
  constructor
  · exact origin_row (radialRow (-1)) (radial_isotropy (-1))
      (by norm_num [radialRow, Quaternion.normSq_def']) ![1,0,((-1 : ℝ) : ℍ),0]
      (radial_polynomial (-1))
  · norm_num [radialRow, Quaternion.normSq_def']

-- A phase-valued linear row fails the SAME full isotropy, not an imposed complex restriction.
example : ¬ OriginIsotropy (fun q : ℍ => 1 + q) := by
  intro h
  have he := axis_even (fun q : ℍ => 1 + q) h 1
  have hr := congrArg (fun q : ℍ => q.re) he
  simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_one] at hr
  linarith

-- Higher real degree is genuinely outside the classification: this radial row has degree4.
example : ¬ ∃ c : ℝ, ∀ q : ℍ,
    (((1 + (normSq q)^2 : ℝ) : ℍ)) = ((1+c*normSq q : ℝ) : ℍ) := by
  rintro ⟨c, hc⟩
  have h1 := congrArg (fun q : ℍ => q.re) (hc 1)
  have h2 := congrArg (fun q : ℍ => q.re) (hc (⟨2,0,0,0⟩ : ℍ))
  have hn : normSq (⟨2,0,0,0⟩ : ℍ) = 4 := by norm_num [Quaternion.normSq_def']
  have hn1 : normSq (1 : ℍ) = 1 := by norm_num [Quaternion.normSq_def']
  rw [hn1] at h1
  rw [hn] at h2
  norm_num only [Quaternion.re_coe] at h1 h2
  linarith

-- The finite readout is an actual squared section difference in the same real Gram metric.
example (t : ℝ) :
    differenceEnergy (fun p q : ℍ => ((inner ℝ p q : ℝ) : ℍ)) t =
      ‖(t : ℍ)‖^2 / t^2 := by
  simpa using differenceEnergy_eq_norm
    (fun p q : ℍ => ((inner ℝ p q : ℝ) : ℍ)) id (fun _ _ => rfl) t

-- The literal norm-cubic kernel gives the target energy3 from its actual off-diagonal row.
example : Tendsto (differenceEnergy Drk.FPL.QuaternionicWeightedCubicAudit.kernel)
    (𝓝[≠] (0 : ℝ)) (𝓝 3) := by
  have h := differenceEnergy_limit Drk.FPL.QuaternionicWeightedCubicAudit.kernel 0
    (fun q => by simp [Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_left])
    (fun q => by simp [Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_left,
      Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_right])
    Drk.FPL.QuaternionicWeightedCubicAudit.diagonal
  simpa using h

private def projectionKernel (p q : ℍ) : ℍ :=
  ((1-normSq p)*(1-normSq q)+4*(p*star q).re) • (1+p*star q)

private theorem projection_row (q : ℍ) : projectionKernel 0 q = ((1-normSq q : ℝ) : ℍ) := by
  simp only [projectionKernel, map_zero, zero_mul, mul_zero, Quaternion.re_zero,
    sub_zero, one_mul, add_zero]
  rw [← Quaternion.coe_one, Quaternion.smul_coe]
  simp only [mul_one]

private theorem projection_star (q : ℍ) : projectionKernel q 0 = star (projectionKernel 0 q) := by
  simp [projectionKernel]

private theorem projection_diagonal (q : ℍ) :
    projectionKernel q q = (((1+normSq q)^3 : ℝ) : ℍ) := by
  rw [projectionKernel, Quaternion.self_mul_star, Quaternion.re_coe]
  rw [← Quaternion.coe_one, ← Quaternion.coe_add, Quaternion.smul_coe]
  congr 1
  ring

-- Same cubic diagonal, but this explicit projector polynomial has a different section metric.
-- Its global positive-measure realization is a separate analytical audit, not claimed here.
example : Tendsto (differenceEnergy projectionKernel) (𝓝[≠] (0 : ℝ)) (𝓝 5) := by
  have h := differenceEnergy_limit projectionKernel (-1)
    (fun q => by simpa using projection_row q) projection_star projection_diagonal
  convert h using 1
  norm_num

-- The quotient at t=0 is conventionally zero; the response theorem correctly uses a punctured limit.
example (K : ℍ → ℍ → ℍ) : differenceEnergy K 0 = 0 := by
  simp [differenceEnergy]

#print axioms Drk.FPL.QuaternionicCubicOriginClassification.radial_of_isotropy
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.axis_even
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.axis_real
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.origin_row
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.differenceEnergy_eq_norm
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.differenceEnergy_formula
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.differenceEnergy_limit
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.constant_origin_of_energy_three
#print axioms Drk.FPL.QuaternionicCubicOriginClassification.kernel_eq_of_energy_three
