import HilbertPolya.DualFaceScaleIdentification
import HilbertPolya.CriticalLineEnergyNecessity
import HilbertPolya.CompactReturnSpectrum

/- Read-only audit of the existing connections. This file is outside both
   source packages. No physical identification or admission premise is added. -/
set_option autoImplicit false
namespace ParticleConnectionAudit
open scoped ComplexOrder
open HilbertPolya.ResponseJet HilbertPolya.DualFaceScaleIdentification
open HilbertPolya.CriticalLineEnergyNecessity

/-- Existing compact channels cannot enter the existing real-frequency energy
realization of -iD with the same Casimir. This is not a no-go theorem for mass. -/
theorem compact_channel_not_real_frequency_energy (k : Fin 4) :
    ¬ AdmitsPositiveEnergy (casimir (compactResponseLabel k)) := by
  rw [positive_energy_iff_casimir_region, response_label_casimir]
  fin_cases k <;> norm_num

/-- The stronger criterion also excludes every positive-definite 2x2 metric,
not just the diagonal presentation, for that same -iD band Hamiltonian. -/
theorem compact_channel_no_positive_metric (k : Fin 4) :
    ¬ ∃ G : Matrix (Fin 2) (Fin 2) ℂ, G.PosDef ∧
      (generalHamiltonian (casimir (compactResponseLabel k))).conjTranspose * G =
        G * generalHamiltonian (casimir (compactResponseLabel k)) := by
  rw [any_positive_metric_iff_casimir_region, response_label_casimir]
  fin_cases k <;> norm_num

#print axioms compact_channel_not_real_frequency_energy
#print axioms compact_channel_no_positive_metric
#print axioms HilbertPolya.DualFaceScaleIdentification.compactGraph_eq_kernelScaleJet
#print axioms HilbertPolya.DualFaceScaleIdentification.kernelScaleGenerator_compactGraph
#print axioms HilbertPolya.DualFaceScaleIdentification.radialSynthesis_eq_radialResponse
#print axioms HilbertPolya.DualFaceScaleIdentification.synthesized_symbol_history
#print axioms HilbertPolya.GeneratorWeightedTrace.readout_hamiltonian_commute
#print axioms HilbertPolya.GeneratorWeightedTrace.ordinary_trace
#print axioms HilbertPolya.NativeRadialSymbol.same_carrier_vacuum_mismatch
#print axioms HilbertPolya.NativeHeatBoost.no_scalar_energy_dilation
#print axioms HilbertPolya.ReturnMatchingReadout.specification_for_any_content
#print axioms HilbertPolya.CompactReturnSpectrum.hamiltonian_characteristic
#print axioms HilbertPolya.CompactReturnSpectrum.weight_multiplicities
end ParticleConnectionAudit
