import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite coordinate certificate for the full three-block slack.
The matrix of Lamzouri's tensor is real in a conjugation-compatible basis.
This file proves the algebra and the conditional inequalities, not the
construction of that basis, the counting identities, or any zeta asymptotic.
-/

noncomputable section
namespace Drk.Exploration.FlagDefect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

def residualEnergy (A : Matrix ι ι ℝ) (d : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - if i = j then d i else 0) ^ 2

theorem residualEnergy_nonneg (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    0 ≤ residualEnergy A d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residualEnergy_eq_zero_iff (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    residualEnergy A d = 0 ↔ ∀ i j, A i j = if i = j then d i else 0 := by
  simp only [residualEnergy, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  simp [Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg, sub_eq_zero]

theorem residualEnergy_expansion (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    residualEnergy A d = energy A - 2 * (∑ i, d i * A i i) + ∑ i, d i ^ 2 := by
  have hrow (i : ι) :
      (∑ j, (A i j - if i = j then d i else 0) ^ 2) =
        (∑ j, A i j ^ 2) - 2 * d i * A i i + d i ^ 2 := by
    calc
      _ = ∑ j, (A i j ^ 2 - (if i = j then 2 * d i * A i i else 0) +
          (if i = j then d i ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j
        · subst j; simp; ring
        · simp [h]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [residualEnergy, hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_assoc, ← Finset.mul_sum, energy]

def blockSum (q : ι → Fin 3) (f : ι → ℝ) (k : Fin 3) : ℝ :=
  ∑ i, if q i = k then f i else 0

def blockSize (q : ι → Fin 3) (k : Fin 3) : ℝ := blockSum q (fun _ => 1) k

def target (q : ι → Fin 3) (i : ι) : ℝ :=
  if q i = 0 then 2 else if q i = 1 then 1 else 0

omit [DecidableEq ι] in
theorem block_partition (q : ι → Fin 3) (f : ι → ℝ) :
    ∑ i, f i = blockSum q f 0 + blockSum q f 1 + blockSum q f 2 := by
  simp only [blockSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : q i = 0 ∨ q i = 1 ∨ q i = 2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem target_expansion (A : Matrix ι ι ℝ) (q : ι → Fin 3) :
    residualEnergy A (target q) = energy A -
      4 * blockSum q (fun i => A i i) 0 - 2 * blockSum q (fun i => A i i) 1 +
      4 * blockSize q 0 + blockSize q 1 := by
  rw [residualEnergy_expansion]
  have h1 : (∑ i, target q i * A i i) =
      2 * blockSum q (fun i => A i i) 0 + blockSum q (fun i => A i i) 1 := by
    simp only [blockSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : q i = 0 ∨ q i = 1 ∨ q i = 2 := by omega
    rcases h with h | h | h <;> simp [target, h]
  have h2 : (∑ i, target q i ^ 2) = 4 * blockSize q 0 + blockSize q 1 := by
    simp only [blockSize, blockSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : q i = 0 ∨ q i = 1 ∨ q i = 2 := by omega
    rcases h with h | h | h
    · simp [target, h]
      norm_num
    · simp [target, h]
    · simp [target, h]
  rw [h1, h2]
  ring

/-- The entire counting slack, including off-diagonal and diagonal losses. -/
theorem slack_identity (A : Matrix ι ι ℝ) (q : ι → Fin 3) (n : ℝ) :
    energy A - 2 * (∑ i, A i i) + n =
      residualEnergy A (target q) +
      2 * (blockSum q (fun i => A i i) 0 - 2 * blockSize q 0) -
      2 * blockSum q (fun i => A i i) 2 + (n - blockSize q 1) := by
  rw [target_expansion, block_partition q (fun i => A i i)]
  ring

/-- The full slack controls distance from the canonical 2/1/0 block target. -/
theorem residualEnergy_le_slack (A : Matrix ι ι ℝ) (q : ι → Fin 3) (n : ℝ)
    (hfirst : 2 * blockSize q 0 ≤ blockSum q (fun i => A i i) 0)
    (hlast : blockSum q (fun i => A i i) 2 ≤ 0)
    (hmiddle : blockSize q 1 ≤ n) :
    residualEnergy A (target q) ≤ energy A - 2 * (∑ i, A i i) + n := by
  rw [slack_identity]
  linarith

theorem count_with_residual (A : Matrix ι ι ℝ) (q : ι → Fin 3) (n M : ℝ)
    (htrace : ∑ i, A i i = M)
    (hfirst : 2 * blockSize q 0 ≤ blockSum q (fun i => A i i) 0)
    (hlast : blockSum q (fun i => A i i) 2 ≤ 0)
    (hmiddle : blockSize q 1 ≤ n) :
    2 * M - energy A + residualEnergy A (target q) ≤ n := by
  have h := residualEnergy_le_slack A q n hfirst hlast hmiddle
  rw [htrace] at h
  linarith

/-- Retaining leakage in both the first and last flag blocks doubles the
last-block contribution. The stronger first-block estimate, exact last-block
trace and comparison of the two leakage quantities are explicit suppliers;
this theorem does not identify either quantity with Fourier features. -/
theorem count_with_residual_and_double_leakage
    (A : Matrix ι ι ℝ) (q : ι → Fin 3) (n M LU LV : ℝ)
    (htrace : ∑ i, A i i = M)
    (hfirst : 2 * blockSize q 0 + 2 * LU ≤ blockSum q (fun i => A i i) 0)
    (hlast : blockSum q (fun i => A i i) 2 = -2 * LV)
    (hmiddle : blockSize q 1 ≤ n)
    (hleakage : LV ≤ LU) :
    2 * M - energy A + residualEnergy A (target q) + 8 * LV ≤ n := by
  have h := slack_identity A q n
  rw [htrace, hlast] at h
  linarith

/-- A nonzero normalized example saturates all abstract scalar constraints. -/
theorem one_dimensional_saturation :
    let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let q : Fin 1 → Fin 3 := fun _ => 1
    energy A - 2 * (∑ i, A i i) + 1 = 0 ∧
      residualEnergy A (target q) = 0 := by
  norm_num [energy, residualEnergy, target]

/-- The spectral penalty in the existing stability rank--trace draft. -/
def spectralPenalty (p : ℝ) : ℝ := if p ≤ 2 then (p - 1) ^ 2 else 2 * p - 3

theorem spectralPenalty_nonneg (p : ℝ) : 0 ≤ spectralPenalty p := by
  unfold spectralPenalty
  split_ifs with h
  · positivity
  · linarith

/-- Scalar minimization behind the proposed finite-Hilbert stability bridge. -/
theorem spectralPenalty_bound (p t : ℝ) (ht : 0 ≤ t) :
    2 * p - 1 + spectralPenalty p ≤ (p - t) ^ 2 + 4 * t := by
  unfold spectralPenalty
  split_ifs with h
  · have hp : 0 ≤ (4 - 2 * p) * t := mul_nonneg (by linarith) ht
    nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg (p - t - 2)]

#print axioms residualEnergy_eq_zero_iff
#print axioms slack_identity
#print axioms residualEnergy_le_slack
#print axioms count_with_residual
#print axioms count_with_residual_and_double_leakage
#print axioms one_dimensional_saturation
#print axioms spectralPenalty_bound

end Drk.Exploration.FlagDefect
