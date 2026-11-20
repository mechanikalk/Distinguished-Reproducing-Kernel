-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.CompactRadialCubicObstruction

/-! The absolute norm matters: the signed polynomial control is positive,
while its literal norm-cubic replacement has negative six-point energy.
The labels are in the full compact affine chart, not a unit-ball test. -/

noncomputable section
open Drk.FPL Drk.FPL.CompactRadialCubicObstruction Quaternion
open scoped BigOperators InnerProductSpace

-- A negative real pairing is changed by the genuine norm.
example : kernel ((1 : ℝ) : ℍ) ((-4 : ℝ) : ℍ) = 27 := by
  rw [kernel_real_labels]
  norm_num

-- Vanishing off-diagonal pairing is allowed; no denominator is used.
example : kernel (((1 / 4 : ℝ)) : ℍ) ((-4 : ℝ) : ℍ) = 0 := by
  rw [kernel_real_labels]
  norm_num

-- The farthest positive real label still has the required cubic diagonal.
example : kernel (probe 2) (probe 2) = 4913 := by
  unfold probe
  rw [kernel_real_labels]
  change |1 + (4 : ℝ) * 4| ^ 3 = 4913
  norm_num

example : energy = -1400 ∧
    (∑ a, ∑ b, coefficient a * coefficient b *
      (1 + realProbe a * realProbe b) ^ 3) = (6700 : ℝ) :=
  ⟨negative_energy, signed_cubic_energy⟩

-- Squaring the same real pairing gives a positive control on this packet.
example :
    (∑ a, ∑ b, coefficient a * coefficient b *
      |1 + realProbe a * realProbe b| ^ 2) = (200 : ℝ) := by
  norm_num [coefficient, realProbe, Fin.sum_univ_succ]

-- Alternating nonzero real gauges cannot repair the negative Gram.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 6 → E)
    (h : ∀ a b, ⟪v a, v b⟫_ℝ =
      (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) * kernel (probe a) (probe b)) :
    False :=
  no_real_gauged_gram v (fun a => (-1 : ℝ) ^ (a : ℕ))
    (fun _ => pow_ne_zero _ (by norm_num)) h

-- The Fano norm calculation restricts to the same real probes.
example : octKernel
    (OctonionicCircleContraction.quaternionSlice ((1 : ℝ) : ℍ))
    (OctonionicCircleContraction.quaternionSlice ((-4 : ℝ) : ℍ)) = 27 := by
  rw [octKernel_quaternionSlice, kernel_real_labels]
  norm_num

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 6 → E)
    (h : ∀ a b, ⟪v a, v b⟫_ℝ =
      octKernel (OctonionicCircleContraction.quaternionSlice (probe a))
        (OctonionicCircleContraction.quaternionSlice (probe b))) : False :=
  no_oct_gram_realization v h

#print axioms kernel_real_labels
#print axioms diagonal
#print axioms signed_cubic_energy
#print axioms negative_energy
#print axioms no_gram_realization
#print axioms no_real_gauged_gram
#print axioms octKernel_quaternionSlice
#print axioms no_oct_gram_realization
