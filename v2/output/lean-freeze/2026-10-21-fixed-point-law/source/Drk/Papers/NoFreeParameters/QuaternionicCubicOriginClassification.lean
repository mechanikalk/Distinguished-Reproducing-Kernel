import Drk.Papers.NoFreeParameters.QuaternionicCompactRecentring
import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
An origin-row supplier for the specified full quaternion-valued compact
category. Full two-factor unit isotropy and an actual degree-at-most-three
polynomial on the REAL axis imply the row `1+c*normSq(q)`. The full row is
not assumed constant and no complex scalar plane is selected.

The value law and low polynomial degree remain explicit category inputs:
neither is inferred here from a general real evaluation operator or from the
full reproductive datum. In particular an H-valued kernel is a more specific
operator category than an arbitrary End_R(H)-valued kernel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicOriginClassification
open Quaternion Filter Topology
open QuaternionicGeneratorContraction (iUnit jUnit)

-- Review role: SUPPORT | QuaternionicCubicOriginClassification.axisPolynomial
def axisPolynomial (c : Fin 4 → ℍ) (t : ℝ) : ℍ :=
  c 0 + t • c 1 + t^2 • c 2 + t^3 • c 3

/-- The precise half-spin value action is on the FULL quaternion value. -/
-- Review role: SUPPORT | QuaternionicCubicOriginClassification.OriginIsotropy
def OriginIsotropy (f : ℍ → ℍ) : Prop :=
  ∀ a b q : ℍ, normSq a = 1 → normSq b = 1 →
    f (a * q * star b) = a * f q * star a

private theorem norm_one : normSq (1 : ℍ) = 1 := by norm_num [normSq_def']
private theorem norm_neg_one : normSq (-1 : ℍ) = 1 := by norm_num [normSq_def']

/-- Unit right rotations determine the entire row from its real-axis values. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.radial_of_isotropy
theorem radial_of_isotropy (f : ℍ → ℍ) (hf : OriginIsotropy f) (q : ℍ) :
    f q = f ((Real.sqrt (normSq q) : ℝ) : ℍ) := by
  by_cases hq : q = 0
  · subst q
    simp
  · let t : ℝ := Real.sqrt (normSq q)
    have hp : 0 < normSq q := lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hq))
    have ht : 0 < t := Real.sqrt_pos.mpr hp
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hs : t^2 = normSq q := Real.sq_sqrt (le_of_lt hp)
    let b : ℍ := t⁻¹ • star q
    have hb : normSq b = 1 := by
      dsimp [b]
      rw [Quaternion.normSq_smul, normSq_star, ← hs]
      field_simp
    have hlabel : (1 : ℍ) * (t : ℍ) * star b = q := by
      simp [b, Quaternion.star_smul, Quaternion.coe_mul_eq_smul, smul_smul, ht0]
    have h := hf 1 b (t : ℍ) norm_one hb
    rw [hlabel] at h
    simpa [t] using h

/-- The real-axis row is even under the actual second-factor sign. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.axis_even
theorem axis_even (f : ℍ → ℍ) (hf : OriginIsotropy f) (t : ℝ) :
    f ((-t : ℝ) : ℍ) = f (t : ℍ) := by
  simpa using hf 1 (-1) (t : ℍ) norm_one norm_neg_one

private theorem fixed_i_j_real (q : ℍ)
    (hi : q = iUnit * q * star iUnit)
    (hj : q = jUnit * q * star jUnit) : q = (q.re : ℍ) := by
  have hx := congrArg (fun z : ℍ => z.imI) hj
  have hy := congrArg (fun z : ℍ => z.imJ) hi
  have hz := congrArg (fun z : ℍ => z.imK) hi
  norm_num [iUnit, jUnit] at hx hy hz
  ext <;> simp <;> linarith

/-- Both isotropy factors, rather than one chosen complex axis, force a real
value on the real radial section. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.axis_real
theorem axis_real (f : ℍ → ℍ) (hf : OriginIsotropy f) (t : ℝ) :
    f (t : ℍ) = ((f (t : ℍ)).re : ℍ) := by
  have hi : normSq iUnit = 1 := by norm_num [iUnit, normSq_def']
  have hj : normSq jUnit = 1 := by norm_num [jUnit, normSq_def']
  apply fixed_i_j_real
  · have h := hf iUnit iUnit (t : ℍ) hi hi
    have he : iUnit * (t : ℍ) * star iUnit = (t : ℍ) := by
      ext <;> norm_num [iUnit]
    rwa [he] at h
  · have h := hf jUnit jUnit (t : ℍ) hj hj
    have he : jUnit * (t : ℍ) * star jUnit = (t : ℍ) := by
      ext <;> norm_num [jUnit]
    rwa [he] at h

private def coordinate (q : ℍ) (a : Fin 4) : ℝ := ![q.re,q.imI,q.imJ,q.imK] a

private theorem odd_coefficients_zero (c : Fin 4 → ℍ)
    (he : ∀ t : ℝ, axisPolynomial c (-t) = axisPolynomial c t) :
    c 1 = 0 ∧ c 3 = 0 := by
  have h1 := he 1
  have h2 := he 2
  have hc (a : Fin 4) : coordinate (c 1) a = 0 ∧ coordinate (c 3) a = 0 := by
    have ha := congrArg (fun q => coordinate q a) h1
    have hb := congrArg (fun q => coordinate q a) h2
    fin_cases a <;> norm_num [coordinate, axisPolynomial] at ha hb ⊢ <;>
      constructor <;> linarith
  constructor
  · apply Quaternion.ext
    · exact (hc 0).1
    · exact (hc 1).1
    · exact (hc 2).1
    · exact (hc 3).1
  · apply Quaternion.ext
    · exact (hc 0).2
    · exact (hc 1).2
    · exact (hc 2).2
    · exact (hc 3).2

/-- Low degree, whole isotropy and the origin value derive the radial row.
Only the one-variable polynomial restriction is supplied; the quaternionic
row on all labels is a conclusion. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.origin_row
theorem origin_row (f : ℍ → ℍ) (hf : OriginIsotropy f) (h0 : f 0 = 1)
    (coeff : Fin 4 → ℍ) (hpoly : ∀ t : ℝ, f (t : ℍ) = axisPolynomial coeff t) :
    ∃ c : ℝ, ∀ q : ℍ, f q = ((1 + c * normSq q : ℝ) : ℍ) := by
  have hcoeff0 : coeff 0 = 1 := by simpa [axisPolynomial] using (hpoly 0).symm.trans h0
  have he : ∀ t : ℝ, axisPolynomial coeff (-t) = axisPolynomial coeff t := by
    intro t
    rw [← hpoly, ← hpoly]
    exact axis_even f hf t
  obtain ⟨hc1, hc3⟩ := odd_coefficients_zero coeff he
  have haxis (t : ℝ) : f (t : ℍ) = 1 + t^2 • coeff 2 := by
    rw [hpoly]
    simp [axisPolynomial, hcoeff0, hc1, hc3]
  have hreal : coeff 2 = ((coeff 2).re : ℍ) := by
    have h := axis_real f hf 1
    rw [haxis] at h
    norm_num at h
    apply Quaternion.ext
    · rfl
    · have he := congrArg (fun z : ℍ => z.imI) h
      simpa using he
    · have he := congrArg (fun z : ℍ => z.imJ) h
      simpa using he
    · have he := congrArg (fun z : ℍ => z.imK) h
      simpa using he
  refine ⟨(coeff 2).re, fun q => ?_⟩
  rw [radial_of_isotropy f hf q, haxis, hreal,
    Real.sq_sqrt Quaternion.normSq_nonneg]
  ext <;> simp [Quaternion.smul_coe]
  ring

/-- The actual finite two-section Gram expression along the real direction.
It depends on off-diagonal kernel values as well as the diagonal. -/
-- Review role: SUPPORT | QuaternionicCubicOriginClassification.differenceEnergy
def differenceEnergy (K : ℍ → ℍ → ℍ) (t : ℝ) : ℝ :=
  (K (t : ℍ) (t : ℍ) - K (t : ℍ) 0 - K 0 (t : ℍ) + K 0 0).re / t^2

/-- Where the kernel is realized by sections, the finite expression is
precisely their squared difference norm, in that same Gram metric. -/
-- Review role: BRIDGE | QuaternionicCubicOriginClassification.differenceEnergy_eq_norm
 theorem differenceEnergy_eq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℍ → ℍ → ℍ) (sections : ℍ → E)
    (hGram : ∀ p q, inner ℝ (sections p) (sections q) = (K p q).re) (t : ℝ) :
    differenceEnergy K t = ‖sections (t : ℍ) - sections 0‖^2 / t^2 := by
  have hsym : (K (t : ℍ) 0).re = (K 0 (t : ℍ)).re := by
    rw [← hGram, ← hGram, real_inner_comm]
  rw [differenceEnergy, norm_sub_sq_real]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hGram, hGram, hGram]
  simp only [Quaternion.re_add, Quaternion.re_sub]
  congr 1
  linarith

/-- The radial origin parameter has a measured effect on the SAME
section-difference energy. This is not a derivative of a log diagonal. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.differenceEnergy_formula
theorem differenceEnergy_formula (K : ℍ → ℍ → ℍ) (c : ℝ)
    (hrow : ∀ q, K 0 q = ((1 + c * normSq q : ℝ) : ℍ))
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (t : ℝ) (ht : t ≠ 0) :
    differenceEnergy K t = 3 - 2*c + 3*t^2 + t^4 := by
  rw [differenceEnergy, hdiag, hstar, hrow, hrow]
  simp only [Quaternion.normSq_coe, Quaternion.star_coe, Quaternion.re_add,
    Quaternion.re_sub, Quaternion.re_coe]
  norm_num only [map_zero, mul_zero, add_zero]
  field_simp
  ring

/-- A punctured local limit is derived from the finite Gram identity, so no
spatial derivative is interchanged with an integral or presentation limit. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.differenceEnergy_limit
theorem differenceEnergy_limit (K : ℍ → ℍ → ℍ) (c : ℝ)
    (hrow : ∀ q, K 0 q = ((1 + c * normSq q : ℝ) : ℍ))
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ)) :
    Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 (3 - 2*c)) := by
  have hp : Tendsto (fun t : ℝ => 3 - 2*c + 3*t^2 + t^4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 - 2*c)) := by
    have hc : Continuous (fun t : ℝ => 3 - 2*c + 3*t^2 + t^4) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := {0}ᶜ)
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (differenceEnergy_formula K c hrow hstar hdiag t (by simpa using ht)).symm

/-- The required coefficient three removes the derived origin parameter;
the whole constant origin row is now a conclusion. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.constant_origin_of_energy_three
theorem constant_origin_of_energy_three (K : ℍ → ℍ → ℍ)
    (hiso : OriginIsotropy (K 0)) (h0 : K 0 0 = 1)
    (coeff : Fin 4 → ℍ) (hpoly : ∀ t : ℝ, K 0 (t : ℍ) = axisPolynomial coeff t)
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (henergy : Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 3)) :
    ∀ q, K 0 q = 1 := by
  obtain ⟨c, hc⟩ := origin_row (K 0) hiso h0 coeff hpoly
  have he := tendsto_nhds_unique (differenceEnergy_limit K c hc hstar hdiag) henergy
  have hz : c = 0 := by linarith
  intro q
  simpa [hz] using hc q

/-- The derived row feeds the previously calculated compact recentering
identity, identifying the full kernel rather than postulating its formula. -/
-- Review role: MAIN | QuaternionicCubicOriginClassification.kernel_eq_of_energy_three
theorem kernel_eq_of_energy_three (K : ℍ → ℍ → ℍ)
    (hcontinuous : ∀ q, Continuous (K q))
    (hiso : OriginIsotropy (K 0)) (h0 : K 0 0 = 1)
    (coeff : Fin 4 → ℍ) (hpoly : ∀ t : ℝ, K 0 (t : ℍ) = axisPolynomial coeff t)
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (henergy : Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 3))
    (htransport : ∀ a q r, QuaternionicCompactRecentring.denominator a q ≠ 0 →
      QuaternionicCompactRecentring.denominator a r ≠ 0 →
      QuaternionicCompactRecentring.rho3 (QuaternionicCompactRecentring.denominator a q) *
        K (QuaternionicCompactRecentring.recentre a q) (QuaternionicCompactRecentring.recentre a r) *
        star (QuaternionicCompactRecentring.rho3 (QuaternionicCompactRecentring.denominator a r)) =
        QuaternionicCompactRecentring.radial a ^ 3 • K q r) :
    K = QuaternionicWeightedCubicAudit.kernel := by
  exact QuaternionicCompactRecentring.kernel_eq_of_recentring K hcontinuous
    (constant_origin_of_energy_three K hiso h0 coeff hpoly hstar hdiag henergy) htransport

end Drk.FPL.QuaternionicCubicOriginClassification
