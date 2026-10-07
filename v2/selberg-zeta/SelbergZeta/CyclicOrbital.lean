import SelbergZeta.HyperbolicTerm
import SelbergZeta.DilationDomain

/-!
The dilation orbital integral over any fundamental domain of the actual cyclic
dilation group. Measure invariance is inherited from its explicit GL(2,R)
realization; the standard strip is proved to be a fundamental domain.
Classification of hyperbolic centralizers in a general discrete group is separate.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Set Matrix

namespace SelbergZeta

def dilationMatrix (a : {r : ℝ // 0 < r}) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), 0; 0, 1]
    (by simpa using a.2.ne')

theorem dilationMatrix_smul (a : {r : ℝ // 0 < r}) (z : ℍ) :
    dilationMatrix a • z = a • z := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by simpa [dilationMatrix, GeneralLinearGroup.det] using a.2)]
  simp [dilationMatrix, num, denom, coe_pos_real_smul, Complex.real_smul]

theorem dilation_smulInvariantMeasure :
    SMulInvariantMeasure {r : ℝ // 0 < r} ℍ volume := by
  constructor
  intro a S hS
  simpa only [dilationMatrix_smul] using
    (SMulInvariantMeasure.measure_preimage_smul (dilationMatrix a) hS)

theorem pointPairVariable_dilation_invariant (a : {r : ℝ // 0 < r}) (z w : ℍ) :
    pointPairVariable (a • z) (a • w) = pointPairVariable z w := by
  simp only [pointPairVariable_eq_cosh, (isometry_pos_mul a).dist_eq]

/-- The explicit value is independent of the cyclic fundamental domain. -/
theorem cyclic_hyperbolic_orbital_integral (Φ : ℝ → ℂ) {t L : ℝ}
    (ht : 0 < t) (hL : 0 < L) {D : Set ℍ}
    (hD : IsFundamentalDomain (Subgroup.zpowers (dilationGenerator L)) D volume)
    (hi : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ •
      Φ (hyperbolicOffset t * (1 + (p.1 / p.2) ^ 2)))
      (univ ×ˢ Ioc 1 (Real.exp L)) volume)
    (hA : Integrable (fun x : ℝ ↦ Φ (hyperbolicOffset t + x ^ 2))) :
    (∫ z in D, Φ (pointPairVariable z (dilationGenerator t • z))) =
      (L / hyperbolicDenominator t) • selbergTransformG Φ t := by
  let H := Subgroup.zpowers (dilationGenerator L)
  letI : MeasurableConstSMul H ℍ := ⟨fun g ↦ (isometry_pos_mul g.1).continuous.measurable⟩
  letI : SMulInvariantMeasure H ℍ volume := by
    letI := dilation_smulInvariantMeasure
    constructor
    intro g S hS
    exact SMulInvariantMeasure.measure_preimage_smul g.1 hS
  have hf : ∀ (g : H) (z : ℍ),
      Φ (pointPairVariable (g • z) (dilationGenerator t • (g • z))) =
        Φ (pointPairVariable z (dilationGenerator t • z)) := by
    intro g z
    change Φ (pointPairVariable (g.1 • z) (dilationGenerator t • (g.1 • z))) = _
    rw [smul_comm, pointPairVariable_dilation_invariant]
  rw [hD.setIntegral_eq (dilationDomain_isFundamentalDomain hL volume) hf]
  exact hyperbolic_dilation_orbital_integral Φ ht hL.le hi hA

end SelbergZeta
