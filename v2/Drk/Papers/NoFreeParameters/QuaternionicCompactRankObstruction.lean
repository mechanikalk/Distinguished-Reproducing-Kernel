import Drk.Papers.NoFreeParameters.QuaternionicCompactSpectralGap
import Drk.Papers.NoFreeParameters.CompactEvaluationFiniteness
import Drk.Papers.NoFreeParameters.CompactKernelParseval

/-!
A rank divisibility test for the specified compact Spin(5)/HP¹ real
half-spin sectors. This is not a sector classification for arbitrary HPⁿ
or for the full Cayley plane.
Their proposed complex dimensions are 4*choose(k+3,3), so their underlying
REAL dimensions are 8*choose(k+3,3). Every finite direct sum with arbitrary
natural multiplicities has real rank divisible by eight. It cannot have
rank twenty, the value forced by a four-real-dimensional value fiber and
the SAME maintained-measure diagonal integral five.

The complete finite decomposition into THESE real representations remains
an explicit identification premise. This file does not prove that every
quaternionic candidate has these sectors, nor derive the value dimension
or integral five from unspecified geometry. It needs neither multiplicity
one nor the previous sector-energy average condition. The arithmetic does
not exclude larger value fibers or a different actual diagonal integral.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCompactRankObstruction

open MeasureTheory
open scoped BigOperators

-- Review role: SUPPORT | QuaternionicCompactRankObstruction.realHalfSpinDimension
def realHalfSpinDimension (k : ℕ) : ℕ := 8 * (k + 3).choose 3

/-- The real dimension is twice the stated COMPLEX half-spin dimension. -/
-- Review role: BRIDGE | QuaternionicCompactRankObstruction.real_dimension_eq_twice_complex
theorem real_dimension_eq_twice_complex (k : ℕ) :
    (realHalfSpinDimension k : ℝ) =
      2 * QuaternionicCompactSpectralGap.sectorDimension k := by
  simp only [realHalfSpinDimension, QuaternionicCompactSpectralGap.sectorDimension,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Repeated sectors and absent sectors are both allowed. Natural
multiplicities preserve divisibility by eight without any multiplicity-one
assumption. -/
-- Review role: MAIN | QuaternionicCompactRankObstruction.sector_sum_divisible_by_eight
theorem sector_sum_divisible_by_eight (S : Finset ℕ) (multiplicity : ℕ → ℕ) :
    8 ∣ ∑ k ∈ S, multiplicity k * realHalfSpinDimension k := by
  apply Finset.dvd_sum
  intro k _
  refine ⟨multiplicity k * (k + 3).choose 3, ?_⟩
  simp only [realHalfSpinDimension]
  ring

/-- The finite real rank cannot be twenty, even with arbitrary repeated
ground sectors or arbitrary finite natural multiplicities. -/
-- Review role: MAIN | QuaternionicCompactRankObstruction.sector_sum_ne_twenty
theorem sector_sum_ne_twenty (S : Finset ℕ) (multiplicity : ℕ → ℕ) :
    (∑ k ∈ S, multiplicity k * realHalfSpinDimension k) ≠ 20 := by
  intro heq
  have h := sector_sum_divisible_by_eight S multiplicity
  rw [heq] at h
  norm_num at h

variable {X H V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V]

/-- The SAME evaluation/adjoint, measure, and diagonal give the rank
twenty contradiction once the actual carrier is identified with the full
finite real half-spin decomposition. No separate finite-H assumption is
inserted: the cited exact-return trace theorem derives it. -/
-- Review role: MAIN | QuaternionicCompactRankObstruction.no_four_value_return_of_half_spin_decomposition
theorem no_four_value_return_of_half_spin_decomposition
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hD : Integrable D μ)
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v)
    (hvalue : Module.finrank ℝ V = 4) (hintegral : (∫ x, D x ∂μ) = 5)
    (S : Finset ℕ) (multiplicity : ℕ → ℕ)
    (hdecomposition : Module.finrank ℝ H =
      ∑ k ∈ S, multiplicity k * realHalfSpinDimension k) : False := by
  have hbalance := CompactEvaluationFiniteness.dimension_eq_of_integrable_diagonal
    μ E D hD hint hparseval hdiag
  rw [hvalue, hintegral, hdecomposition] at hbalance
  have hrank : (∑ k ∈ S, multiplicity k * realHalfSpinDimension k) = 20 := by
    exact_mod_cast hbalance
  exact sector_sum_ne_twenty S multiplicity hrank

variable [TopologicalSpace X] [CompactSpace X]

/-- A direct construction test: literal full-valued kernel convolution
supplies Parseval, measure finiteness, and the finite-rank trace balance.
After the stated compactness, full-energy continuity, separation and
same-kernel convolution hypotheses, the additional geometric suppliers are
the specified real-sector identification, value dimension four, and the
SAME-measure diagonal integral five. -/
-- Review role: MAIN | QuaternionicCompactRankObstruction.no_four_value_convolution_of_half_spin_decomposition
theorem no_four_value_convolution_of_half_spin_decomposition
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b)
    (hvalue : Module.finrank ℝ V = 4) (hintegral : (∫ x, D x ∂μ) = 5)
    (S : Finset ℕ) (multiplicity : ℕ → ℕ)
    (hdecomposition : Module.finrank ℝ H =
      ∑ k ∈ S, multiplicity k * realHalfSpinDimension k) : False := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [hvalue]
    norm_num)
  have hbalance := (CompactKernelParseval.finite_and_dimension_of_convolution
    μ E D hseparate henergy hpos hdiag hint hreturn).2
  rw [hvalue, hintegral, hdecomposition] at hbalance
  have hrank : (∑ k ∈ S, multiplicity k * realHalfSpinDimension k) = 20 := by
    exact_mod_cast hbalance
  exact sector_sum_ne_twenty S multiplicity hrank

end Drk.FPL.QuaternionicCompactRankObstruction
