import Drk.Papers.NoFreeParameters.CompactCubicEvaluationCommutant
import Drk.Papers.NoFreeParameters.CompactCubicSemilinearTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL CompactCubicSections CompactCubicKernelLift
open CompactCubicEvaluationCommutant CompactCubicSemilinearTransport KernelJetCarrier

-- Origin evaluation is the exact constant-section projection, not a
-- tangent approximation or a chosen two-dimensional section subcarrier.
example (f : sectionSpace) : energy 0 (energy 0 f) = energy 0 f := by
  simp [energy, kernelVector, kernelSection, kernel, overlap]

-- The same family retains every highest-degree polynomial coefficient.
example (z : Vec) :
    (energy (![0, (1 / 2 : ℂ)] : Vec)
      (coordinateEquiv (Pi.single 9 1)) : Vec → ℂ) z =
        (1 / 8 : ℂ) * (1 + z 1 / 2) ^ 3 := by
  norm_num [energy, coordinateEquiv_apply, synthesis_apply, monomial,
    firstDegree, secondDegree, kernelVector, kernelSection, kernel, overlap,
    Fin.sum_univ_succ, Pi.single_apply, Fin.ext_iff, map_ofNat, div_eq_mul_inv]

-- The nonreal datum comes from strictly interior actual kernel labels.
example :
    (∑ i, Complex.normSq ((![Complex.I / 2, 0] : Vec) i)) < 1 ∧
    (∑ i, Complex.normSq ((![(1 / 2 : ℂ), 0] : Vec) i)) < 1 ∧
    (kernel true 3 (![Complex.I / 2, 0] : Vec) ![(1 / 2 : ℂ), 0]).im = 47 / 64 := by
  rw [nonreal_kernel_probe]
  norm_num [Fin.sum_univ_two, map_div₀, map_ofNat]

-- Complex scalars need not be unitary: this commutant calculation does not
-- silently impose norm preservation on the tested real-linear operator.
example (w : Vec) (f : sectionSpace) :
    (2 + 3 * Complex.I) • energy w f = energy w ((2 + 3 * Complex.I) • f) :=
  scalar_commutes_energy _ _ _

-- Any real-linear common commutant is determined by its value on the single
-- constant section; this is a conclusion about the FULL cubic carrier.
example (T : sectionSpace →ₗ[ℝ] sectionSpace)
    (hcomm : ∀ w f, T (energy w f) = energy w (T f))
    (hone : T (kernelVector 0) = kernelVector 0) : ∀ f, T f = f := by
  obtain ⟨a, ha⟩ := commutant_scalar T hcomm
  have he := congrArg (fun f : sectionSpace => (f : Vec → ℂ) 0)
    ((ha (kernelVector 0)).symm.trans hone)
  have h1 : a = 1 := by
    simpa [kernelVector, kernelSection, kernel, overlap] using he
  simpa [h1] using ha

-- The actual Galois conjugation is real-linear on the same full carrier,
-- but fails to commute with this family pointwise. It instead transports
-- the labels; common commutation and normalization are distinct properties.
example : ¬ ∀ w f, conjugation (energy w f) = energy w (conjugation f) := by
  intro h
  obtain ⟨a, ha⟩ := commutant_scalar conjugation.toLinearMap h
  apply conjugation_not_complex_linear
  refine ⟨a • (LinearMap.id : sectionSpace →ₗ[ℂ] sectionSpace), ?_⟩
  intro f
  exact (ha f).symm

#print axioms energy_kernelVector
#print axioms energy_origin_section
#print axioms nonreal_kernel_probe
#print axioms commutant_scalar
#print axioms scalar_commutes_energy
