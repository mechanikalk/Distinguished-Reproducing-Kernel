import Drk.Papers.NoFreeParameters.QuaternionicCompactRankObstruction

/-! Real-sector divisibility controls. These do not identify the sector
decomposition or diagonal integral of an unspecified reproductive candidate. -/
noncomputable section
open MeasureTheory
open Drk.FPL.QuaternionicCompactRankObstruction
open scoped BigOperators

-- The real/complex factor is essential: ground sector complex4 is real8;
-- first sector complex16 is real32.
example :
    Drk.FPL.QuaternionicCompactSpectralGap.sectorDimension 0 = 4 ∧
      realHalfSpinDimension 0 = 8 ∧
      Drk.FPL.QuaternionicCompactSpectralGap.sectorDimension 1 = 16 ∧
      realHalfSpinDimension 1 = 32 := by
  norm_num [realHalfSpinDimension,
    Drk.FPL.QuaternionicCompactSpectralGap.sectorDimension]

-- No number of repeated ground sectors can repair rank20. Multiplicity
-- one is not used, unlike the earlier dimension-weighted energy gap.
example (n : ℕ) : n * realHalfSpinDimension 0 ≠ 20 := by
  simpa using sector_sum_ne_twenty {0} (fun _ => n)

-- This arithmetic DOES allow value dimension8 with the SAME integral5:
-- the ground and first sectors together have real rank40.
example :
    (∑ k ∈ ({0,1} : Finset ℕ), realHalfSpinDimension k) = 40 ∧
      (40 : ℕ) = 8 * 5 := by
  norm_num [realHalfSpinDimension]

-- Zero multiplicities and empty selections are permitted by divisibility;
-- nonzero rank is supplied by the actual evaluation balance, not inserted.
example (S : Finset ℕ) :
    (∑ k ∈ S, (0 : ℕ) * realHalfSpinDimension k) = 0 ∧
      8 ∣ ∑ k ∈ S, (0 : ℕ) * realHalfSpinDimension k := by
  exact ⟨by simp, sector_sum_divisible_by_eight S (fun _ => 0)⟩

-- The repeated-sector combination that can give energy-average3 has real
-- rank80. The rank20 obstruction survives that earlier loophole.
example : (∑ k ∈ ({0,1} : Finset ℕ),
    (if k = 0 then 6 else 1) * realHalfSpinDimension k) = 80 := by
  norm_num [realHalfSpinDimension]

-- Four actual real value coordinates, full evaluator/adjoint and SAME μ:
-- the contradiction consumes the explicitly identified whole-carrier sum.
example {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) (E : X → H →L[ℝ] EuclideanSpace ℝ (Fin 4)) (D : X → ℝ)
    (hD : Integrable D μ)
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v)
    (hintegral : (∫ x, D x ∂μ) = 5)
    (S : Finset ℕ) (multiplicity : ℕ → ℕ)
    (hdecomposition : Module.finrank ℝ H =
      ∑ k ∈ S, multiplicity k * realHalfSpinDimension k) : False := by
  exact no_four_value_return_of_half_spin_decomposition μ E D hD hint hparseval
    hdiag (by simp) hintegral S multiplicity hdecomposition

-- Literal operator-valued convolution now supplies Parseval, finite μ,
-- and the rank balance. None of those is separately assumed in this test.
example {X H : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) (E : X → H →L[ℝ] EuclideanSpace ℝ (Fin 4)) (D : X → ℝ)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v)
    (hint : ∀ a b, Integrable (fun x => Drk.FPL.EvaluationKernelReproduction.kernel E a x ∘L
      Drk.FPL.EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, Drk.FPL.EvaluationKernelReproduction.kernel E a x ∘L
      Drk.FPL.EvaluationKernelReproduction.kernel E x b ∂μ) =
        Drk.FPL.EvaluationKernelReproduction.kernel E a b)
    (hintegral : (∫ x, D x ∂μ) = 5)
    (S : Finset ℕ) (multiplicity : ℕ → ℕ)
    (hdecomposition : Module.finrank ℝ H =
      ∑ k ∈ S, multiplicity k * realHalfSpinDimension k) : False := by
  exact no_four_value_convolution_of_half_spin_decomposition μ E D
    hseparate henergy hpos hdiag hint hreturn (by simp) hintegral S multiplicity hdecomposition

#print axioms Drk.FPL.QuaternionicCompactRankObstruction.real_dimension_eq_twice_complex
#print axioms Drk.FPL.QuaternionicCompactRankObstruction.sector_sum_divisible_by_eight
#print axioms Drk.FPL.QuaternionicCompactRankObstruction.sector_sum_ne_twenty
#print axioms Drk.FPL.QuaternionicCompactRankObstruction.no_four_value_return_of_half_spin_decomposition
#print axioms Drk.FPL.QuaternionicCompactRankObstruction.no_four_value_convolution_of_half_spin_decomposition
-- Review setup: SUPPORT | diagnostic examples and axiom reports
