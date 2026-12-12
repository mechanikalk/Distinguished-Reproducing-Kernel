import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure
import Drk.Papers.NoFreeParameters.FinitePhaseObstruction

/-!
Calculate the finite phase witness for the raw section integral appearing in
the working paper. With the same reproducing kernel and measure, this operator
fixes every kernel section and every scalar multiple of one. Consequently a
phase carried only as a common section coefficient produces a zero witness at
every iterate of this specified operator.

This is a calculation of a source-defined section rule, not a countermodel to
the full DRK datum. It does not identify section projection with an arbitrary
whole-state successor, establish proper whole-state carriage, or select an
admitted domain. In particular it distinguishes this raw rule from the
implemented geometric successor, whose section label is transported first.
-/

noncomputable section
namespace Drk.FPL.PhaseWitnessSupplierAudit

open MeasureTheory
open Drk.DRK
open SymmetricCandidateStates FinitePhaseObstruction

variable {X : Type*} [MeasurableSpace X]

/-- Raw evaluation of a section against the maintained kernel and measure. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.rawSectionReturn
def rawSectionReturn (μ : Measure X) (K : X → X → ℂ) (f : X → ℂ) : X → ℂ :=
  fun z => ∫ x, K z x * f x ∂μ

/-- The scaled-section integral is well posed under the same reproducing measure. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.raw_scaled_kernel_integrable
theorem raw_scaled_kernel_integrable (μ : Measure X) (K : X → X → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w z : X) (c : ℂ) :
    Integrable (fun x => K z x * (c * K x w)) μ := by
  have hintegrand : (fun x => K z x * (c * K x w)) =
      (fun x => c * (K z x * K x w)) := by
    funext x
    ring
  rw [hintegrand]
  exact (hK.1 z w).const_mul c

/-- Exact kernel reproduction fixes each kernel section under the raw rule. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.rawSectionReturn_kernel
theorem rawSectionReturn_kernel (μ : Measure X) (K : X → X → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : X) :
    rawSectionReturn μ K (fun x => K x w) = fun z => K z w := by
  funext z
  exact hK.2 z w

/-- A phase coefficient is retained as a coefficient, with no change of section label. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.rawSectionReturn_scaled_kernel
theorem rawSectionReturn_scaled_kernel (μ : Measure X) (K : X → X → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : X) (c : ℂ) :
    rawSectionReturn μ K (fun x => c * K x w) = fun z => c * K z w := by
  funext z
  unfold rawSectionReturn
  have hintegrand : (fun x => K z x * (c * K x w)) =
      (fun x => c * (K z x * K x w)) := by
    funext x
    ring
  rw [hintegrand]
  calc
    (∫ x, c * (K z x * K x w) ∂μ) = c * (∫ x, K z x * K x w ∂μ) :=
      integral_const_mul (μ := μ) c (fun x => K z x * K x w)
    _ = c * K z w := congrArg (fun t : ℂ => c * t) (hK.2 z w)

/-- Repeated raw evaluation does not convert a common coefficient into a label change. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.iterate_rawSectionReturn_scaled_kernel
theorem iterate_rawSectionReturn_scaled_kernel (μ : Measure X) (K : X → X → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : X) (c : ℂ) (j : ℕ) :
    (rawSectionReturn μ K)^[j] (fun x => c * K x w) = fun z => c * K z w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    exact rawSectionReturn_scaled_kernel μ K hK w c

/-- The unscaled kernel section likewise remains unchanged at every event. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.iterate_rawSectionReturn_kernel
theorem iterate_rawSectionReturn_kernel (μ : Measure X) (K : X → X → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : X) (j : ℕ) :
    (rawSectionReturn μ K)^[j] (fun x => K x w) = fun z => K z w := by
  simpa only [one_mul] using
    iterate_rawSectionReturn_scaled_kernel μ K hK w 1 j

/-- Common scalar phase dependence gives zero raw witness, without dividing
by or rescaling either returned section. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.raw_phaseWitness_eq_zero
theorem raw_phaseWitness_eq_zero {n : ℕ} [MeasurableSpace (Vec n)]
    (μ : Measure (Vec n)) (K : Vec n → Vec n → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : Vec n)
    (c : ℂ → ℂ) (η δ : ℂ) (z : Vec n) :
    phaseWitness (fun θ => rawSectionReturn μ K (fun x => c θ * K x w))
      η δ z = 0 := by
  simp only [phaseWitness, rawSectionReturn_scaled_kernel μ K hK]
  ring

/-- The same vanishing survives every recursive application of this raw
section rule. No claim about a generic whole-state action is used. -/
-- Review role: SUPPORT | PhaseWitnessSupplierAudit.iterate_raw_phaseWitness_eq_zero
theorem iterate_raw_phaseWitness_eq_zero {n : ℕ} [MeasurableSpace (Vec n)]
    (μ : Measure (Vec n)) (K : Vec n → Vec n → ℂ)
    (hK : FixedMeasure.ReproducesWith μ K) (w : Vec n)
    (c : ℂ → ℂ) (η δ : ℂ) (z : Vec n) (j : ℕ) :
    phaseWitness (fun θ => (rawSectionReturn μ K)^[j] (fun x => c θ * K x w))
      η δ z = 0 := by
  simp only [phaseWitness, iterate_rawSectionReturn_scaled_kernel μ K hK]
  ring

end Drk.FPL.PhaseWitnessSupplierAudit
