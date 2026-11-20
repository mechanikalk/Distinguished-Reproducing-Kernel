import Drk.Papers.NoFreeParameters.QuaternionicCompactSpectralGap

/-! Finite arithmetic checks only. The spectral identification and the
reproducing-projector origin of the dimension weights remain separate. -/

noncomputable section
open Drk.FPL.QuaternionicCompactSpectralGap
open scoped BigOperators

-- The ground sector has average one.
example :
    (∑ k ∈ ({0} : Finset ℕ), sectorDimension k * sectorEnergy k) /
      (∑ k ∈ ({0} : Finset ℕ), sectorDimension k) = 1 := by
  norm_num [sectorDimension, sectorEnergy]

-- The next sector has average six.
example :
    (∑ k ∈ ({1} : Finset ℕ), sectorDimension k * sectorEnergy k) /
      (∑ k ∈ ({1} : Finset ℕ), sectorDimension k) = 6 := by
  norm_num [sectorDimension, sectorEnergy, Nat.choose]

-- Together their ACTUAL dimension weights are four and sixteen, giving five.
example :
    (∑ k ∈ ({0, 1} : Finset ℕ), sectorDimension k * sectorEnergy k) /
      (∑ k ∈ ({0, 1} : Finset ℕ), sectorDimension k) = 5 := by
  norm_num [sectorDimension, sectorEnergy, Nat.choose]

-- The sharp first positive defect is48; the ground defect is−8.
example : sectorDefect 0 = -8 ∧ sectorDefect 1 = 48 := by
  norm_num [sectorDefect, sectorDimension, sectorEnergy, Nat.choose]

-- Arbitrary probability weights CAN give three. They are not projection weights.
example : (3/5 : ℝ) * sectorEnergy 0 + (2/5 : ℝ) * sectorEnergy 1 = 3 ∧
    (3/5 : ℝ) + 2/5 = 1 := by
  norm_num [sectorEnergy]

-- Six copies of the zero sector also cancel the one-sector defect exactly:
-- distinct/multiplicity-one selection is essential to the theorem.
example :
    ((6 : ℝ) * sectorDimension 0 * sectorEnergy 0 + sectorDimension 1 * sectorEnergy 1) /
      (6 * sectorDimension 0 + sectorDimension 1) = 3 := by
  norm_num [sectorDimension, sectorEnergy, Nat.choose]

-- The exclusion applies to an arbitrary nonempty finite DISTINCT selection.
example (S : Finset ℕ) (hS : S.Nonempty) :
    (∑ k ∈ S, sectorDimension k * sectorEnergy k) /
      (∑ k ∈ S, sectorDimension k) ≠ 3 := weighted_average_ne_three S hS

#print axioms dimension_pos
#print axioms zero_defect
#print axioms positive_sector_defect
#print axioms finite_defect_dichotomy
#print axioms weighted_sum_ne_three
#print axioms dimension_sum_pos
#print axioms weighted_average_ne_three
-- Review setup: SUPPORT | diagnostic examples and axiom reports
