import Concise.HermitianCycles
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Arbitrary signed closed cycles

This module uses the actual signed rank-three Hermitian forms from
`HermitianCycles`. A finite permutation first makes the reindexing argument
explicit; `finRotate m` then gives the manuscript's cyclic successor, including
the final edge back to the first point. Repeated points are allowed.

Source: `algebraic/compact-dual-invariants/tex/main.tex`, signed closed-cycle
definition 2844–2865, projective descent 2902–2916, antiunitary conjugation and
argument modulo 2π at 3705–3721. Every source-facing theorem retains m ≥ 2,
nonzero diagonals, and nonzero adjacent pairings. No arithmetic proof-member
encoding is asserted here.
-/

noncomputable section

namespace Concise.ClosedCycles

open HermitianCycles
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def permutationCycle (compact : Bool) (σ : Equiv.Perm ι)
    (x : ι → Homogeneous) : ℂ :=
  ∏ i, signedHermitian compact (x i) (x (σ i)) / signedHermitian compact (x i) (x i)

def CycleDomain (compact : Bool) (σ : Equiv.Perm ι) (x : ι → Homogeneous) : Prop :=
  ∀ i, signedHermitian compact (x i) (x i) ≠ 0 ∧
    signedHermitian compact (x i) (x (σ i)) ≠ 0

theorem permutationCycle_ne_zero (compact : Bool) (σ : Equiv.Perm ι)
    (x : ι → Homogeneous) (hdomain : CycleDomain compact σ x) :
    permutationCycle compact σ x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact div_ne_zero (hdomain i).2 (hdomain i).1

omit [Fintype ι] in
theorem rescaled_cycle_domain (compact : Bool) (σ : Equiv.Perm ι)
    (x : ι → Homogeneous) (hdomain : CycleDomain compact σ x)
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    CycleDomain compact σ (fun i => a i • x i) := by
  intro i
  simp only [signedHermitian_smul]
  exact ⟨mul_ne_zero (mul_ne_zero (ha i) (star_ne_zero.mpr (ha i))) (hdomain i).1,
    mul_ne_zero (mul_ne_zero (ha i) (star_ne_zero.mpr (ha (σ i)))) (hdomain i).2⟩

/-- Reindexing the endpoint weights proves descent for every finite permutation. -/
theorem permutation_projective_descent (compact : Bool) (σ : Equiv.Perm ι)
    (x : ι → Homogeneous) (_hdomain : CycleDomain compact σ x)
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    permutationCycle compact σ (fun i => a i • x i) = permutationCycle compact σ x := by
  have hedge (i : ι) :
      signedHermitian compact (a i • x i) (a (σ i) • x (σ i)) /
        signedHermitian compact (a i • x i) (a i • x i) =
      (star (a (σ i)) / star (a i)) *
        (signedHermitian compact (x i) (x (σ i)) / signedHermitian compact (x i) (x i)) := by
    rw [signedHermitian_smul, signedHermitian_smul]
    calc
      _ = (star (a (σ i)) * signedHermitian compact (x i) (x (σ i))) /
          (star (a i) * signedHermitian compact (x i) (x i)) := by
        simpa only [mul_assoc] using mul_div_mul_left
          (star (a (σ i)) * signedHermitian compact (x i) (x (σ i)))
          (star (a i) * signedHermitian compact (x i) (x i)) (ha i)
      _ = _ := (div_mul_div_comm _ _ _ _).symm
  have hcancel : (∏ i, star (a (σ i)) / star (a i)) = (1 : ℂ) := by
    rw [Finset.prod_div_distrib, Equiv.prod_comp σ (fun i => star (a i))]
    exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => star_ne_zero.mpr (ha i)))
  unfold permutationCycle
  simp_rw [hedge]
  rw [Finset.prod_mul_distrib, hcancel, one_mul]

omit [Fintype ι] in
theorem antiunitary_cycle_domain (compact : Bool) (C : SignedAntiunitary compact)
    (σ : Equiv.Perm ι) (x : ι → Homogeneous) (hdomain : CycleDomain compact σ x) :
    CycleDomain compact σ (fun i => C.toEquiv (x i)) := by
  intro i
  simp only [C.pairing_map]
  exact ⟨star_ne_zero.mpr (hdomain i).1, star_ne_zero.mpr (hdomain i).2⟩

theorem permutationCycle_conjugated (compact : Bool) (C : SignedAntiunitary compact)
    (σ : Equiv.Perm ι) (x : ι → Homogeneous) (_hdomain : CycleDomain compact σ x) :
    permutationCycle compact σ (fun i => C.toEquiv (x i)) =
      star (permutationCycle compact σ x) := by
  simp only [permutationCycle, C.pairing_map, star_prod, star_div₀]

/-- The manuscript's closed m-cycle, with i+1 read cyclically. -/
def closedCycle (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous) : ℂ :=
  permutationCycle compact (finRotate m) x

def ClosedCycleDomain (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous) : Prop :=
  2 ≤ m ∧ CycleDomain compact (finRotate m) x

theorem closedCycle_ne_zero (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous)
    (hdomain : ClosedCycleDomain compact x) : closedCycle compact x ≠ 0 :=
  permutationCycle_ne_zero compact (finRotate m) x hdomain.2

theorem closedCycle_affine (compact : Bool) {m : ℕ} (u : Fin m → Affine) :
    closedCycle compact (fun i => affineLift (u i)) =
      ∏ i, signedDenominator compact (u i) (u (finRotate m i)) /
        signedDenominator compact (u i) (u i) := by
  simp only [closedCycle, permutationCycle, affine_pairing]

theorem closedCycle_rescaled_domain (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous)
    (hdomain : ClosedCycleDomain compact x) (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0) :
    ClosedCycleDomain compact (fun i => a i • x i) :=
  ⟨hdomain.1, rescaled_cycle_domain compact (finRotate m) x hdomain.2 a ha⟩

/-- `CDI:signed-closed-kernel-cycles:proposition:diagonal-projective-descent`,
CDI 2902–2916, for every m ≥ 2 on its entire nonzero closed-cycle domain. -/
theorem diagonal_projective_descent (compact : Bool) {m : ℕ} (x : Fin m → Homogeneous)
    (hdomain : ClosedCycleDomain compact x) (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0) :
    closedCycle compact (fun i => a i • x i) = closedCycle compact x :=
  permutation_projective_descent compact (finRotate m) x hdomain.2 a ha

theorem antiunitary_closedCycle_domain (compact : Bool) (C : SignedAntiunitary compact)
    {m : ℕ} (x : Fin m → Homogeneous) (hdomain : ClosedCycleDomain compact x) :
    ClosedCycleDomain compact (fun i => C.toEquiv (x i)) :=
  ⟨hdomain.1, antiunitary_cycle_domain compact C (finRotate m) x hdomain.2⟩

/-- The exact-value clause of
`CDI:antiunitary-phase-reversal:proposition:closed-cycles-are-conjugated`,
CDI 3705–3721. -/
theorem closed_cycles_conjugated (compact : Bool) (C : SignedAntiunitary compact)
    {m : ℕ} (x : Fin m → Homogeneous) (hdomain : ClosedCycleDomain compact x) :
    closedCycle compact (fun i => C.toEquiv (x i)) = star (closedCycle compact x) :=
  permutationCycle_conjugated compact C (finRotate m) x hdomain.2

/-- The phase clause of the same source proposition, interpreted modulo 2π.
The source domain ensures the cycle value and its conjugate are nonzero. -/
theorem closed_cycle_phase_reversal (compact : Bool) (C : SignedAntiunitary compact)
    {m : ℕ} (x : Fin m → Homogeneous) (hdomain : ClosedCycleDomain compact x) :
    (Complex.arg (closedCycle compact (fun i => C.toEquiv (x i))) : Real.Angle) =
      -(Complex.arg (closedCycle compact x) : Real.Angle) := by
  rw [closed_cycles_conjugated compact C x hdomain]
  exact Complex.arg_conj_coe_angle _

/-- The pair case of `CDI:signed-closed-kernel-cycles:proposition:first-cycle-cases`
(2867–2876), with the source's norm-square pair modulus. -/
theorem first_cycle_pair (compact : Bool) (x : Fin 2 → Homogeneous)
    (_hdomain : ClosedCycleDomain compact x) :
    closedCycle compact x =
      (Complex.normSq (signedHermitian compact (x 0) (x 1)) : ℂ) /
        (signedHermitian compact (x 0) (x 0) * signedHermitian compact (x 1) (x 1)) := by
  simp only [closedCycle, permutationCycle, Fin.prod_univ_two, finRotate_succ_apply]
  simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl]
  rw [div_mul_div_comm, signedHermitian_swap compact (x 0) (x 1)]
  rw [Complex.star_def, Complex.mul_conj]

/-- The triangle case of the same named source proposition. The invariant is
the unsigned normalized triangle, without the Cartan minus sign. -/
theorem first_cycle_triangle (compact : Bool) (x : Fin 3 → Homogeneous)
    (_hdomain : ClosedCycleDomain compact x) :
    closedCycle compact x = omega compact (x 0) (x 1) (x 2) := by
  simp only [closedCycle, permutationCycle, Fin.prod_univ_three, finRotate_succ_apply,
    omega, Drk.FPL.KernelTriplePhase.normalizedTriple, Drk.FPL.KernelTriplePhase.triple]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  rw [div_mul_div_comm, div_mul_div_comm]

end Concise.ClosedCycles
