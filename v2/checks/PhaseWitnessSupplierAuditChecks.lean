import Drk.Papers.NoFreeParameters.PhaseWitnessSupplierAudit

#print axioms Drk.FPL.PhaseWitnessSupplierAudit.raw_scaled_kernel_integrable
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.rawSectionReturn_kernel
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.rawSectionReturn_scaled_kernel
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.iterate_rawSectionReturn_scaled_kernel
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.iterate_rawSectionReturn_kernel
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.raw_phaseWitness_eq_zero
#print axioms Drk.FPL.PhaseWitnessSupplierAudit.iterate_raw_phaseWitness_eq_zero

open MeasureTheory Drk.DRK Drk.FPL.SymmetricCandidateStates
open Drk.FPL.FinitePhaseObstruction Drk.FPL.PhaseWitnessSupplierAudit

-- A determinant phase supplied as the actual scalar section coefficient is
-- retained, but it still produces no finite shape witness at any event.
example {n : ℕ} [MeasurableSpace (Vec n)]
    (μ : Measure (Vec n)) (K : Vec n → Vec n → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w z : Vec n)
    (η δ : ℂ) (j : ℕ) :
    phaseWitness (fun θ => (rawSectionReturn μ K)^[j] (fun x => θ * K x w))
      η δ z = 0 :=
  iterate_raw_phaseWitness_eq_zero μ K hK w id η δ z j

-- A phase retained only in other state metadata does not enter this integral.
example {n : ℕ} [MeasurableSpace (Vec n)]
    (μ : Measure (Vec n)) (K : Vec n → Vec n → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w z : Vec n)
    (η δ : ℂ) (j : ℕ) :
    phaseWitness (fun _ => (rawSectionReturn μ K)^[j] (fun x => K x w))
      η δ z = 0 := by
  simpa only [one_mul] using
    iterate_raw_phaseWitness_eq_zero μ K hK w (fun _ => 1) η δ z j
