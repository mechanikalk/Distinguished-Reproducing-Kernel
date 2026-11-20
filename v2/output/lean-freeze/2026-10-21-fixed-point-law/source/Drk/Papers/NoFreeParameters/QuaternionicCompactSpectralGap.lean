import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Arithmetic of the proposed compact half-spin sector data
`d_k = 4 * choose (k+3) 3` and `e_k = 1 + k*(k+4)`.
This file does not prove a Spin(5) representation decomposition, identify its
spectrum with a reproductive operator, or derive the weights from a maintained
projector measure. It proves the consequence for nonempty FINITE DISTINCT
sector selections, with precisely the displayed dimension weights.

Multiplicity-one matters: the single zero sector contributes defect -8,
whereas every positive sector contributes at least 48. Arbitrary weights or
repeated zero sectors are outside this theorem and can give average three.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCompactSpectralGap

open scoped BigOperators

-- Review role: SUPPORT | QuaternionicCompactSpectralGap.sectorDimension
def sectorDimension (k : ℕ) : ℝ := 4 * ((k + 3).choose 3 : ℝ)

-- Review role: SUPPORT | QuaternionicCompactSpectralGap.sectorEnergy
def sectorEnergy (k : ℕ) : ℝ := 1 + (k : ℝ) * ((k : ℝ) + 4)

-- Review role: SUPPORT | QuaternionicCompactSpectralGap.sectorDefect
def sectorDefect (k : ℕ) : ℝ := sectorDimension k * (sectorEnergy k - 3)

-- Review role: SUPPORT | QuaternionicCompactSpectralGap.dimension_pos
theorem dimension_pos (k : ℕ) : 0 < sectorDimension k := by
  have hp : 0 < (k + 3).choose 3 := Nat.choose_pos (by omega)
  have hc : (0 : ℝ) < ((k + 3).choose 3 : ℝ) := by exact_mod_cast hp
  dsimp [sectorDimension]
  positivity

-- Review role: BRIDGE | QuaternionicCompactSpectralGap.zero_defect
theorem zero_defect : sectorDefect 0 = -8 := by
  norm_num [sectorDefect, sectorDimension, sectorEnergy]

/-- Every positive sector outweighs the unique possible negative sector. -/
-- Review role: BRIDGE | QuaternionicCompactSpectralGap.positive_sector_defect
theorem positive_sector_defect (k : ℕ) (hk : 0 < k) : 48 ≤ sectorDefect k := by
  have hchoose : 4 ≤ (k + 3).choose 3 := by
    have h := Nat.choose_le_choose 3 (show 4 ≤ k + 3 by omega)
    norm_num at h
    exact h
  have hc : (4 : ℝ) ≤ ((k + 3).choose 3 : ℝ) := by exact_mod_cast hchoose
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : 16 ≤ sectorDimension k := by dsimp [sectorDimension]; linarith
  have he : 3 ≤ sectorEnergy k - 3 := by dsimp [sectorEnergy]; nlinarith
  dsimp [sectorDefect]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)]

/-- Distinct sectors leave either the single negative value -8, or a total
defect at least 40. This is the exact role of finite-set selection. -/
-- Review role: MAIN | QuaternionicCompactSpectralGap.finite_defect_dichotomy
theorem finite_defect_dichotomy (S : Finset ℕ) (hS : S.Nonempty) :
    (S = {0} ∧ ∑ k ∈ S, sectorDefect k = -8) ∨
      40 ≤ ∑ k ∈ S, sectorDefect k := by
  by_cases hpos : ∃ k ∈ S, k ≠ 0
  · right
    obtain ⟨k, hk, hk0⟩ := hpos
    have hnonneg : ∀ j ∈ S.erase 0, 0 ≤ sectorDefect j := by
      intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      have h := positive_sector_defect j (Nat.pos_of_ne_zero hj0)
      linarith
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_erase.mpr ⟨hk0, hk⟩)
    have hlarge := positive_sector_defect k (Nat.pos_of_ne_zero hk0)
    by_cases hz : 0 ∈ S
    · have hsum := Finset.sum_erase_add S sectorDefect hz
      rw [zero_defect] at hsum
      linarith
    · rw [Finset.erase_eq_of_notMem hz] at hsingle
      linarith
  · have hzero : ∀ k ∈ S, k = 0 := by
      intro k hk
      by_contra hk0
      exact hpos ⟨k, hk, hk0⟩
    obtain ⟨k, hk⟩ := hS
    have hz : 0 ∈ S := by simpa [hzero k hk] using hk
    have hsingle : S = {0} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => hzero j hj, fun hj => hj ▸ hz⟩
    left
    exact ⟨hsingle, by simp [hsingle, zero_defect]⟩

/-- No nonempty finite collection with its stated dimension weights has
energy sum equal to three times its dimension. -/
-- Review role: MAIN | QuaternionicCompactSpectralGap.weighted_sum_ne_three
theorem weighted_sum_ne_three (S : Finset ℕ) (hS : S.Nonempty) :
    (∑ k ∈ S, sectorDimension k * sectorEnergy k) ≠
      3 * ∑ k ∈ S, sectorDimension k := by
  have hdef : (∑ k ∈ S, sectorDefect k) =
      (∑ k ∈ S, sectorDimension k * sectorEnergy k) -
        3 * ∑ k ∈ S, sectorDimension k := by
    simp only [sectorDefect, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  intro heq
  rw [heq, sub_self] at hdef
  rcases finite_defect_dichotomy S hS with ⟨_, h⟩ | h <;> linarith

-- Review role: SUPPORT | QuaternionicCompactSpectralGap.dimension_sum_pos
theorem dimension_sum_pos (S : Finset ℕ) (hS : S.Nonempty) :
    0 < ∑ k ∈ S, sectorDimension k := by
  exact Finset.sum_pos (fun k _ => dimension_pos k) hS

/-- The normalized dimension-weighted average cannot be three. -/
-- Review role: MAIN | QuaternionicCompactSpectralGap.weighted_average_ne_three
theorem weighted_average_ne_three (S : Finset ℕ) (hS : S.Nonempty) :
    (∑ k ∈ S, sectorDimension k * sectorEnergy k) /
      (∑ k ∈ S, sectorDimension k) ≠ 3 := by
  intro h
  have hden := ne_of_gt (dimension_sum_pos S hS)
  have heq := (div_eq_iff hden).mp h
  exact weighted_sum_ne_three S hS heq

end Drk.FPL.QuaternionicCompactSpectralGap
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
