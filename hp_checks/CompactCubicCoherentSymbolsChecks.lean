import HilbertPolya.CompactCubicCoherentSymbols

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HilbertPolya.CompactCubicCoherentSymbols Drk.FPL.CompactCubicSections
open Drk.FPL.CompactCubicQuotientMetric Drk.FPL.KernelJetCarrier

-- The full operator carrier has 100 complex dimensions, while the original
-- section carrier still has exactly ten. No replacement of either is made.
example : Module.finrank ℂ sectionSpace = 10 ∧ Module.finrank ℂ Operators = 100 :=
  ⟨sectionSpace_finrank, operator_finrank⟩

-- The normalized scalar symbol uses the actual kernel diagonal, which is
-- nonconstant. The origin evaluation energy has symbol (1+|z|^2)^(-3).
example (z : Vec) : symbol (energy 0) z = 1 / (diagonal z : ℂ) := by
  rw [symbol_energy]
  simp [kernel, overlap]

example : symbol (energy 0) ![(1 / 2 : ℂ), 0] = (64 / 125 : ℂ) := by
  rw [symbol_energy]
  norm_num [kernel, overlap, diagonal, Fin.sum_univ_two, Complex.normSq_apply]

-- Actual covariance is derived for any exact unweighted kernel symmetry.
example (e : Vec ≃ Vec) (hK : PreservesKernel e) (A : Operators) (z : Vec) :
    symbol ((lift e hK).conj A) (e z) = symbol A z := symbol_covariant e hK A z

#print axioms carrier_kernel
#print axioms evaluation_section
#print axioms kernel_diagonal
#print axioms linearMap_eq_of_probe_sections
#print axioms lift_apply
#print axioms lift_section
#print axioms feature_energy_apply
#print axioms feature_energy_adjoint
#print axioms operator_finrank
#print axioms diagonal_nonzero
#print axioms twoPoint_inner
#print axioms symbol_inner
#print axioms twoPoint_identity
#print axioms symbol_identity
#print axioms symbol_add
#print axioms symbol_smul
#print axioms twoPoint_injective
#print axioms symbol_real_of_self_adjoint
#print axioms twoPoint_rankOne
#print axioms symbol_rankOne
#print axioms energy_eq_rankOne
#print axioms symbol_energy
#print axioms twoPoint_covariant
#print axioms diagonal_covariant
#print axioms symbol_covariant
