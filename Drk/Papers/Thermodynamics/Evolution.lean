import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Thermodynamics: Admissible Evolution

First formal interface for normalization preservation and entropy monotonicity
under admissible evolution.
-/

namespace Drk
namespace Thermodynamics

open MeasureTheory
open scoped BigOperators

universe u

/-- Total mass of a finite density.  This is the finite-state analogue of
integration against the exact-normalized realized measure. -/
def finiteTotalMass {Point : Type u} [Fintype Point] (ρ : Point -> ℝ) : ℝ :=
  ∑ A, ρ A

/-- A finite probability density relative to counting measure. -/
structure FiniteProbabilityDensity (Point : Type u) [Fintype Point] where
  density : Point -> ℝ
  density_nonneg : ∀ A, 0 ≤ density A
  totalMass_eq_one : finiteTotalMass density = 1

/-- Finite Shannon entropy for a nonnegative density, using mathlib's
continuous extension `Real.negMulLog x = -x * log x` at `x = 0`. -/
noncomputable def finiteEntropy {Point : Type u} [Fintype Point]
    (ρ : Point -> ℝ) : ℝ :=
  ∑ A, Real.negMulLog (ρ A)

/-- Finite-state version of an admissible evolution kernel.

This is a theorem-bearing finite model of Definition 4.1: the kernel is
nonnegative and both row- and column-stochastic.  The column-stochastic field is
the one used for normalization preservation; the row-stochastic field is the
Jensen/entropy side of admissibility.
-/
structure FiniteAdmissibleEvolutionKernel (Point : Type u) [Fintype Point] where
  kernel : Point -> Point -> ℝ
  kernel_nonneg : ∀ A B, 0 ≤ kernel A B
  column_stochastic : ∀ B, (∑ A, kernel A B) = 1
  row_stochastic : ∀ A, (∑ B, kernel A B) = 1

namespace FiniteAdmissibleEvolutionKernel

variable {Point : Type u} [Fintype Point]
variable (K : FiniteAdmissibleEvolutionKernel Point)

/-- Definition 4.2 in the finite-state model. -/
def evolveDensity (ρ : Point -> ℝ) (A : Point) : ℝ :=
  ∑ B, K.kernel A B * ρ B

/-- The finite evolved density is nonnegative when the initial density is
nonnegative. -/
theorem evolveDensity_nonneg {ρ : Point -> ℝ}
    (hρ : ∀ B, 0 ≤ ρ B) (A : Point) :
    0 ≤ K.evolveDensity ρ A := by
  unfold evolveDensity
  exact Finset.sum_nonneg fun B _ => mul_nonneg (K.kernel_nonneg A B) (hρ B)

/-- Proposition 4.3 in the finite-state model: column-stochastic admissible
evolution preserves total mass. -/
theorem finiteTotalMass_evolveDensity_eq (ρ : Point -> ℝ) :
    finiteTotalMass (K.evolveDensity ρ) = finiteTotalMass ρ := by
  unfold finiteTotalMass evolveDensity
  calc
    (∑ A, ∑ B, K.kernel A B * ρ B)
        = ∑ B, ∑ A, K.kernel A B * ρ B := by
          exact Finset.sum_comm
    _ = ∑ B, (∑ A, K.kernel A B) * ρ B := by
          simp [Finset.sum_mul]
    _ = ∑ B, ρ B := by
          simp [K.column_stochastic]

/-- Probability-density normalization is preserved by finite admissible
evolution. -/
theorem finiteTotalMass_evolveDensity_eq_one {ρ : Point -> ℝ}
    (hρ : finiteTotalMass ρ = 1) :
    finiteTotalMass (K.evolveDensity ρ) = 1 := by
  rw [K.finiteTotalMass_evolveDensity_eq ρ, hρ]

/-- Proposition 4.3 as a finite probability-density constructor. -/
def evolveProbabilityDensity (ρ : FiniteProbabilityDensity Point) :
    FiniteProbabilityDensity Point where
  density := K.evolveDensity ρ.density
  density_nonneg := K.evolveDensity_nonneg ρ.density_nonneg
  totalMass_eq_one := K.finiteTotalMass_evolveDensity_eq_one ρ.totalMass_eq_one

@[simp]
theorem evolveProbabilityDensity_density (ρ : FiniteProbabilityDensity Point) :
    (K.evolveProbabilityDensity ρ).density = K.evolveDensity ρ.density :=
  rfl

/-- The evolved finite probability density is normalized. -/
theorem evolveProbabilityDensity_totalMass_eq_one
    (ρ : FiniteProbabilityDensity Point) :
    finiteTotalMass (K.evolveProbabilityDensity ρ).density = 1 :=
  (K.evolveProbabilityDensity ρ).totalMass_eq_one

/-- Finite Jensen step for one row of a doubly stochastic admissible kernel. -/
theorem row_entropy_le_entropy_evolveDensity
    (ρ : FiniteProbabilityDensity Point) (A : Point) :
    (∑ B, K.kernel A B * Real.negMulLog (ρ.density B)) ≤
      Real.negMulLog (K.evolveDensity ρ.density A) := by
  simpa [evolveDensity, smul_eq_mul] using
    Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ)
      (w := fun B => K.kernel A B)
      (p := fun B => ρ.density B)
      (fun B _ => K.kernel_nonneg A B)
      (K.row_stochastic A)
      (fun B _ => ρ.density_nonneg B)

/-- Finite second-law theorem: a doubly stochastic admissible kernel does not
decrease finite Shannon entropy. -/
theorem finiteEntropy_le_evolveDensity
    (ρ : FiniteProbabilityDensity Point) :
    finiteEntropy ρ.density ≤ finiteEntropy (K.evolveDensity ρ.density) := by
  calc
    finiteEntropy ρ.density
        = ∑ B, (∑ A, K.kernel A B) * Real.negMulLog (ρ.density B) := by
          simp [finiteEntropy, K.column_stochastic]
    _ = ∑ B, ∑ A, K.kernel A B * Real.negMulLog (ρ.density B) := by
          simp [Finset.sum_mul]
    _ = ∑ A, ∑ B, K.kernel A B * Real.negMulLog (ρ.density B) := by
          exact Finset.sum_comm
    _ ≤ ∑ A, Real.negMulLog (K.evolveDensity ρ.density A) := by
          exact Finset.sum_le_sum fun A _ =>
            K.row_entropy_le_entropy_evolveDensity ρ A
    _ = finiteEntropy (K.evolveDensity ρ.density) := by
          rfl

/-- Probability-density constructor form of finite entropy monotonicity. -/
theorem finiteEntropy_le_evolveProbabilityDensity
    (ρ : FiniteProbabilityDensity Point) :
    finiteEntropy ρ.density ≤
      finiteEntropy (K.evolveProbabilityDensity ρ).density := by
  simpa using K.finiteEntropy_le_evolveDensity ρ

end FiniteAdmissibleEvolutionKernel

/-- A probability density relative to an arbitrary measure.

This is the measure-level analogue of `FiniteProbabilityDensity`; analytic
facts such as measurability and integrability remain part of the imported
measure-theoretic layer, while this interface records the probability
normalization used by the thermodynamics paper.
-/
structure MeasureProbabilityDensity
    (Point : Type u) [MeasurableSpace Point] (μ : Measure Point) where
  density : Point -> ℝ
  density_nonneg_ae : ∀ᵐ A ∂μ, 0 ≤ density A
  integral_density_eq_one : ∫ A, density A ∂μ = 1

/-- Measure-level admissible evolution kernel interface.

The fields name the analytic obligations that are not finite algebra:
nonnegativity, row/column stochasticity, product integrability for the Fubini
step, and nonnegativity of evolved densities.  The Lean theorem below then
uses mathlib's Fubini theorem plus column stochasticity to prove normalization
preservation.
-/
structure MeasureAdmissibleEvolutionKernel
    (Point : Type u) [MeasurableSpace Point] (μ : Measure Point) where
  kernel : Point -> Point -> ℝ
  kernel_nonneg_ae : ∀ᵐ A ∂μ, ∀ᵐ B ∂μ, 0 ≤ kernel A B
  column_stochastic_ae : ∀ᵐ B ∂μ, (∫ A, kernel A B ∂μ) = 1
  row_stochastic_ae : ∀ᵐ A ∂μ, (∫ B, kernel A B ∂μ) = 1
  evolveDensity_integrable :
    ∀ ρ : MeasureProbabilityDensity Point μ,
      Integrable
        (Function.uncurry fun A B => kernel A B * ρ.density B)
        (μ.prod μ)
  evolveDensity_nonneg_ae :
    ∀ ρ : MeasureProbabilityDensity Point μ,
      ∀ᵐ A ∂μ, 0 ≤ ∫ B, kernel A B * ρ.density B ∂μ

namespace MeasureAdmissibleEvolutionKernel

variable {Point : Type u} [MeasurableSpace Point] {μ : Measure Point}
variable (K : MeasureAdmissibleEvolutionKernel Point μ)

/-- Definition 4.2 in the measure-level interface. -/
noncomputable def evolveDensity (ρ : MeasureProbabilityDensity Point μ)
    (A : Point) : ℝ :=
  ∫ B, K.kernel A B * ρ.density B ∂μ

/-- The evolved density is nonnegative almost everywhere, by the explicit
analytic field of the admissible-kernel interface. -/
theorem evolveDensity_nonneg_ae_of_admissible
    (ρ : MeasureProbabilityDensity Point μ) :
    ∀ᵐ A ∂μ, 0 ≤ K.evolveDensity ρ A := by
  simpa [evolveDensity] using K.evolveDensity_nonneg_ae ρ

/-- Proposition 4.3 in the measure-level interface: the analytic Fubini
identity preserves total mass. -/
theorem measureTotalMass_evolveDensity_eq
    [SFinite μ]
    (ρ : MeasureProbabilityDensity Point μ) :
    ∫ A, K.evolveDensity ρ A ∂μ = ∫ B, ρ.density B ∂μ := by
  dsimp [evolveDensity]
  rw [MeasureTheory.integral_integral_swap (K.evolveDensity_integrable ρ)]
  refine integral_congr_ae ?_
  filter_upwards [K.column_stochastic_ae] with B hB
  rw [MeasureTheory.integral_mul_const, hB, one_mul]

/-- Probability-density normalization is preserved by measure-level
admissible evolution. -/
theorem measureTotalMass_evolveDensity_eq_one
    [SFinite μ]
    (ρ : MeasureProbabilityDensity Point μ) :
    ∫ A, K.evolveDensity ρ A ∂μ = 1 := by
  rw [K.measureTotalMass_evolveDensity_eq ρ, ρ.integral_density_eq_one]

/-- Proposition 4.3 as a measure-level probability-density constructor. -/
noncomputable def evolveProbabilityDensity
    [SFinite μ]
    (ρ : MeasureProbabilityDensity Point μ) : MeasureProbabilityDensity Point μ where
  density := K.evolveDensity ρ
  density_nonneg_ae := K.evolveDensity_nonneg_ae_of_admissible ρ
  integral_density_eq_one := K.measureTotalMass_evolveDensity_eq_one ρ

@[simp]
theorem evolveProbabilityDensity_density
    [SFinite μ]
    (ρ : MeasureProbabilityDensity Point μ) :
    (K.evolveProbabilityDensity ρ).density = K.evolveDensity ρ :=
  rfl

/-- The evolved measure-level probability density is normalized. -/
theorem evolveProbabilityDensity_integral_density_eq_one
    [SFinite μ]
    (ρ : MeasureProbabilityDensity Point μ) :
    ∫ A, (K.evolveProbabilityDensity ρ).density A ∂μ = 1 :=
  (K.evolveProbabilityDensity ρ).integral_density_eq_one

end MeasureAdmissibleEvolutionKernel

/-- Fubini-reduced mass-preservation data for Proposition 4.3.

The actual integral/Fubini proof supplies the three scalar equalities below:
initial mass is one, the kernel column mass is one, and evolved mass factors
through those two quantities.
-/
structure MassPreservationData where
  initialMass : ℝ
  kernelColumnMass : ℝ
  evolvedMass : ℝ
  initialMass_eq_one : initialMass = 1
  kernelColumnMass_eq_one : kernelColumnMass = 1
  evolvedMass_eq : evolvedMass = initialMass * kernelColumnMass

namespace MassPreservationData

variable (D : MassPreservationData)

/-- Proposition 4.3: admissible evolution preserves normalization. -/
theorem evolvedMass_eq_one : D.evolvedMass = 1 := by
  rw [D.evolvedMass_eq, D.initialMass_eq_one, D.kernelColumnMass_eq_one, one_mul]

end MassPreservationData

/-- Monotonicity package for Theorem 4.5 after the Jensen/Markov-kernel
argument has been discharged. -/
structure EntropyMonotonicityData (Time : Type u) [Preorder Time] where
  entropy : Time -> ℝ
  entropy_mono : Monotone entropy

namespace EntropyMonotonicityData

variable {Time : Type u} [Preorder Time] (D : EntropyMonotonicityData Time)

/-- Theorem 4.5, composable-time form. -/
theorem entropy_le_of_le {t₁ t₂ : Time} (h : t₁ ≤ t₂) :
    D.entropy t₁ ≤ D.entropy t₂ :=
  D.entropy_mono h

end EntropyMonotonicityData

end Thermodynamics
end Drk
