import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Dimension selection from the full determinant-one stabilizer of one coordinate
anchor, trace balance, and a nonzero scalar quadratic for the SAME matrix Q.

Explicit phase diagonals and signed swaps calculate the stabilizer commutant
in dimensions greater than two. Scalar action on the complement is a result,
not an input. The endpoint then excludes dimensions zero, one, and above two.
No single-pair formula, skewness, noncollinearity, or normalized frequency is
assumed. The one-anchor stabilizer is essential: it is not silently replaced
by the generally smaller stabilizer of the pair (u, Q u).

These are algebraic implications. An application to the full DRK construction
must supply covariance, trace, and the nonzero quadratic for its actual common
represented generator. This module does not infer those from Realizes alone
or add them to the datum as axioms. Earlier selection routes remain intact.
-/

noncomputable section
open Matrix
namespace Drk.FPL.SymmetricGeneratorSelection

variable {n : ℕ}

-- Review role: SUPPORT | SymmetricGeneratorSelection.phaseEntries
def phaseEntries (j k : Fin n) (i : Fin n) : ℂ :=
  (if i = j then Complex.I else 1) * (if i = k then -Complex.I else 1)
-- Review role: SUPPORT | SymmetricGeneratorSelection.phaseMatrix
def phaseMatrix (j k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (phaseEntries j k)

-- Review role: SUPPORT | SymmetricGeneratorSelection.phaseMatrix_unitary
theorem phaseMatrix_unitary (j k : Fin n) :
    (phaseMatrix j k).conjTranspose * phaseMatrix j k = 1 := by
  rw [phaseMatrix, diagonal_conjTranspose, diagonal_mul_diagonal]
  have hd : (fun i => star (phaseEntries j k i) * phaseEntries j k i) = fun _ => (1 : ℂ) := by
    funext i
    simp only [phaseEntries]
    split_ifs <;> simp
  change diagonal (fun i => star (phaseEntries j k i) * phaseEntries j k i) = 1
  rw [hd, diagonal_one]

-- Review role: SUPPORT | SymmetricGeneratorSelection.phaseMatrix_det
theorem phaseMatrix_det (j k : Fin n) : (phaseMatrix j k).det = 1 := by
  rw [phaseMatrix, det_diagonal]
  simp only [phaseEntries]
  rw [Finset.prod_mul_distrib]
  simp

-- Review role: SUPPORT | SymmetricGeneratorSelection.phaseMatrix_fix
theorem phaseMatrix_fix (a j k : Fin n) (hja : j ≠ a) (hka : k ≠ a) :
    (phaseMatrix j k).mulVec (Pi.single a (1 : ℂ)) = Pi.single a 1 := by
  ext i
  rw [phaseMatrix, mulVec_diagonal]
  by_cases hi : i = a
  · subst i
    simp [phaseEntries, Ne.symm hja, Ne.symm hka]
  · simp [hi]

-- Review role: SUPPORT | SymmetricGeneratorSelection.StabilizerCommutes
def StabilizerCommutes (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ W : Matrix (Fin n) (Fin n) ℂ,
    W.conjTranspose * W = 1 → W.det = 1 →
    W.mulVec (Pi.single a (1 : ℂ)) = Pi.single a 1 → W * Q = Q * W

-- Review role: SUPPORT | SymmetricGeneratorSelection.entry_zero_of_phases
theorem entry_zero_of_phases (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : StabilizerCommutes a Q) (j k : Fin n) (hja : j ≠ a) (hka : k ≠ a)
    (r s : Fin n) (hdiff : phaseEntries j k r ≠ phaseEntries j k s) : Q r s = 0 := by
  have h := congrArg (fun M => M r s)
    (hQ (phaseMatrix j k) (phaseMatrix_unitary j k) (phaseMatrix_det j k)
      (phaseMatrix_fix a j k hja hka))
  change (diagonal (phaseEntries j k) * Q) r s = (Q * diagonal (phaseEntries j k)) r s at h
  simp only [diagonal_mul, mul_diagonal] at h
  have hz : (phaseEntries j k r - phaseEntries j k s) * Q r s = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdiff)

-- Review role: BRIDGE | SymmetricGeneratorSelection.offdiagonal_zero
theorem offdiagonal_zero (hn : 2 < n) (a : Fin n)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : StabilizerCommutes a Q)
    (r s : Fin n) (hrs : r ≠ s) : Q r s = 0 := by
  by_cases hra : r = a
  · subst r
    have hsa : s ≠ a := Ne.symm hrs
    obtain ⟨k, hka, hks⟩ := Fin.exists_ne_and_ne_of_two_lt a s hn
    apply entry_zero_of_phases a Q hQ s k hsa hka a s
    simp [phaseEntries, hrs, Ne.symm hka, Ne.symm hks, Complex.ext_iff]
  · by_cases hsa : s = a
    · subst s
      obtain ⟨k, hka, hkr⟩ := Fin.exists_ne_and_ne_of_two_lt a r hn
      apply entry_zero_of_phases a Q hQ r k hra hka r a
      simp [phaseEntries, Ne.symm hra, Ne.symm hka, Ne.symm hkr, Complex.ext_iff]
    · apply entry_zero_of_phases a Q hQ r s hra hsa r s
      norm_num [phaseEntries, hrs, Ne.symm hrs, Complex.ext_iff]

-- Review role: SUPPORT | SymmetricGeneratorSelection.signEntries
def signEntries (j : Fin n) (i : Fin n) : ℂ := if i = j then -1 else 1

-- Review role: SUPPORT | SymmetricGeneratorSelection.signedSwap
def signedSwap (j k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (signEntries j) * swap ℂ j k

-- Review role: SUPPORT | SymmetricGeneratorSelection.signMatrix_unitary
theorem signMatrix_unitary (j : Fin n) :
    (diagonal (signEntries j)).conjTranspose * diagonal (signEntries j) = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  have hd : (fun i => star (signEntries j i) * signEntries j i) = fun _ => (1 : ℂ) := by
    funext i
    simp only [signEntries]
    split_ifs <;> simp
  change diagonal (fun i => star (signEntries j i) * signEntries j i) = 1
  rw [hd, diagonal_one]

-- Review role: SUPPORT | SymmetricGeneratorSelection.signedSwap_unitary
theorem signedSwap_unitary (j k : Fin n) :
    (signedSwap j k).conjTranspose * signedSwap j k = 1 := by
  rw [signedSwap, conjTranspose_mul, conjTranspose_swap]
  calc
    swap ℂ j k * (diagonal (signEntries j)).conjTranspose *
        (diagonal (signEntries j) * swap ℂ j k) =
      swap ℂ j k * ((diagonal (signEntries j)).conjTranspose * diagonal (signEntries j)) *
        swap ℂ j k := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [signMatrix_unitary, Matrix.mul_one, swap_mul_self]

-- Review role: SUPPORT | SymmetricGeneratorSelection.signedSwap_det
theorem signedSwap_det (j k : Fin n) (hjk : j ≠ k) : (signedSwap j k).det = 1 := by
  simp [signedSwap, det_mul, det_diagonal, signEntries, swap, Equiv.Perm.sign_swap hjk]

-- Review role: SUPPORT | SymmetricGeneratorSelection.signedSwap_fix
theorem signedSwap_fix (a j k : Fin n) (hja : j ≠ a) (hka : k ≠ a) :
    (signedSwap j k).mulVec (Pi.single a (1 : ℂ)) = Pi.single a 1 := by
  have hs : (swap ℂ j k).mulVec (Pi.single a (1 : ℂ)) = Pi.single a 1 := by
    rw [swap_mulVec]
    ext i
    simp only [Function.comp_apply, Pi.single_apply]
    have heq : Equiv.swap j k i = a ↔ i = a := by
      constructor
      · intro h
        have h' := congrArg (Equiv.swap j k) h
        simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hja) (Ne.symm hka)] using h'
      · intro h
        subst i
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hja) (Ne.symm hka)
    simp only [heq]
  rw [signedSwap, ← mulVec_mulVec, hs]
  ext i
  rw [mulVec_diagonal]
  by_cases hi : i = a
  · subst i
    simp [signEntries, Ne.symm hja]
  · simp [hi]

-- Review role: BRIDGE | SymmetricGeneratorSelection.complement_diagonal_equal
theorem complement_diagonal_equal (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : StabilizerCommutes a Q) (j k : Fin n) (hja : j ≠ a) (hka : k ≠ a) :
    Q j j = Q k k := by
  by_cases hjk : j = k
  · simp [hjk]
  have h := congrArg (fun M => M j k)
    (hQ (signedSwap j k) (signedSwap_unitary j k) (signedSwap_det j k hjk)
      (signedSwap_fix a j k hja hka))
  change ((diagonal (signEntries j) * swap ℂ j k) * Q) j k =
    (Q * (diagonal (signEntries j) * swap ℂ j k)) j k at h
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q] at h
  simp [diagonal_mul, mul_diagonal, signEntries] at h
  exact h.symm

/-- Actual calculation of the coordinate-anchor stabilizer commutant. -/
-- Review role: BRIDGE | SymmetricGeneratorSelection.diagonal_form
theorem diagonal_form (hn : 2 < n) (a : Fin n)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : StabilizerCommutes a Q)
    (j : Fin n) (hja : j ≠ a) :
    Q = diagonal (fun i => Q j j + if i = a then Q a a - Q j j else 0) := by
  ext r s
  by_cases hrs : r = s
  · subst s
    rw [diagonal_apply_eq]
    by_cases hra : r = a
    · simp [hra]
    · simp only [hra, if_false, add_zero]
      exact complement_diagonal_equal a Q hQ r j hra hja
  · rw [diagonal_apply_ne _ hrs]
    exact offdiagonal_zero hn a Q hQ r s hrs

/-- A generator invariant under the determinant-one coordinate-anchor
stabilizer cannot have a nonzero scalar square and zero trace in n > 2.
No intrinsic single-pair formula, skewness, or scalar-complement premise is used. -/
-- Review role: ALTERNATIVE | SymmetricGeneratorSelection.dimension_le_two
theorem dimension_le_two (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : StabilizerCommutes a Q) (κ : ℂ) (hκ : κ ≠ 0)
    (hquad : Q * Q = κ • 1) (htrace : Q.trace = 0) : n ≤ 2 := by
  by_contra! hn
  obtain ⟨j, hja, _⟩ := Fin.exists_ne_and_ne_of_two_lt a a hn
  have hdiag := diagonal_form hn a Q hQ j hja
  have hlam : Q a a * Q a a = κ := by
    have h := congrArg (fun M => M a a) hquad
    rw [hdiag, diagonal_mul_diagonal] at h
    simpa using h
  have hc : Q j j * Q j j = κ := by
    have h := congrArg (fun M => M j j) hquad
    rw [hdiag, diagonal_mul_diagonal] at h
    simpa [hja] using h
  have ht : Q a a + ((n : ℂ) - 1) * Q j j = 0 := by
    rw [hdiag, trace_diagonal] at htrace
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htrace
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at htrace
    linear_combination htrace
  have heq : Q a a = -((n : ℂ) - 1) * Q j j := by
    linear_combination ht
  have hsqmul : (((n : ℂ) - 1) * ((n : ℂ) - 1)) * κ = κ := by
    calc
      (((n : ℂ) - 1) * ((n : ℂ) - 1)) * κ =
          (((n : ℂ) - 1) * ((n : ℂ) - 1)) * (Q j j * Q j j) := by rw [hc]
      _ = Q a a * Q a a := by rw [heq]; ring
      _ = κ := hlam
  have hz : (n : ℂ) * ((n : ℂ) - 2) * κ = 0 := by
    linear_combination hsqmul
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have heqC : (n : ℂ) = 2 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_right hκ)).resolve_left hnC)
  have heqN : n = 2 := by exact_mod_cast heqC
  omega

/-- The anchor excludes n=0; zero trace excludes n=1 when κ is nonzero. -/
-- Review role: ALTERNATIVE | SymmetricGeneratorSelection.dimension_eq_two
theorem dimension_eq_two (a : Fin n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : StabilizerCommutes a Q) (κ : ℂ) (hκ : κ ≠ 0)
    (hquad : Q * Q = κ • 1) (htrace : Q.trace = 0) : n = 2 := by
  have hle := dimension_le_two a Q hQ κ hκ hquad htrace
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 a
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    have hentry : Q 0 0 = 0 := by simpa [Matrix.trace, Matrix.diag] using htrace
    have hs := congrArg (fun M => M (0 : Fin 1) (0 : Fin 1)) hquad
    have hk : κ = 0 := by simpa [Matrix.mul_apply, hentry] using hs.symm
    exact hκ hk
  omega

/-- Conjugation covariance supplies the commutation hypothesis without a
separate inverse or coordinate normal-form premise. -/
-- Review role: ALTERNATIVE | SymmetricGeneratorSelection.dimension_eq_two_of_covariance
theorem dimension_eq_two_of_covariance (a : Fin n)
    (Q : Matrix (Fin n) (Fin n) ℂ)
    (hcov : ∀ W : Matrix (Fin n) (Fin n) ℂ,
      W.conjTranspose * W = 1 → W.det = 1 →
      W.mulVec (Pi.single a (1 : ℂ)) = Pi.single a 1 →
      W * Q * W.conjTranspose = Q)
    (κ : ℂ) (hκ : κ ≠ 0) (hquad : Q * Q = κ • 1)
    (htrace : Q.trace = 0) : n = 2 := by
  apply dimension_eq_two a Q ?_ κ hκ hquad htrace
  intro W hW hdet hfix
  have hc := hcov W hW hdet hfix
  calc
    W * Q = (W * Q * W.conjTranspose) * W := by
      simp only [Matrix.mul_assoc, hW, Matrix.mul_one]
    _ = Q * W := congrArg (fun M => M * W) hc

end Drk.FPL.SymmetricGeneratorSelection
