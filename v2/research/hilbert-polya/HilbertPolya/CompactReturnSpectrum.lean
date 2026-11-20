import HilbertPolya.CompactCubicCoherentSymbols
import Drk.Papers.NoFreeParameters.HamiltonianReturn

/-!
The finite return spectrum on all ten actual compact cubic sections.

In label eigen-coordinates Q=diag(i,-i), inverse section pullback sends
(z0,z1) to (-i z0,i z1).  The section Hamiltonian weights are consequently
a-b on z0^a z1^b, opposite to the label Hamiltonian weights.  The third
homogeneous coordinate has weight zero and exponent 3-a-b.  The carrier and
its ten independent coordinates are the ones derived in the paper baseline.
No arithmetic spectral input or infinite-dimensional spectral identification
is made here.
-/

noncomputable section
namespace HilbertPolya.CompactReturnSpectrum
open Drk.FPL.CompactCubicSections
open Matrix

def thirdDegree (j : Fin 10) : ℕ := 3 - firstDegree j - secondDegree j

theorem homogeneous_degree_three (j : Fin 10) :
    firstDegree j + secondDegree j + thirdDegree j = 3 := by
  fin_cases j <;> norm_num [firstDegree, secondDegree, thirdDegree]

theorem multiindices_complete (a b : ℕ) (h : a + b ≤ 3) :
    ∃ j : Fin 10, firstDegree j = a ∧ secondDegree j = b := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at h
  all_goals decide

def weight (j : Fin 10) : ℤ := (firstDegree j : ℤ) - secondDegree j

theorem weight_list : weight = ![0, 1, 2, 3, -1, 0, 1, -2, -1, -3] := by
  funext j
  fin_cases j <;> norm_num [weight, firstDegree, secondDegree]

def multiplicity (k : ℤ) : ℕ := (Finset.univ.filter (fun j : Fin 10 => weight j = k)).card

theorem weight_multiplicities :
    (fun j : Fin 7 => multiplicity ((j : ℤ) - 3)) = ![1, 1, 2, 2, 2, 1, 1] := by
  funext j
  fin_cases j <;> decide

theorem weight_bound (j : Fin 10) : -3 ≤ weight j ∧ weight j ≤ 3 := by
  fin_cases j <;> norm_num [weight, firstDegree, secondDegree]

def coefficientHamiltonian : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c j := (weight j : ℂ) * c j
  map_add' c d := by ext j; simp [mul_add]
  map_smul' a c := by ext j; simp [mul_left_comm]

/-- The operator is on the actual cubic section space, via its derived
injective coefficient equivalence. -/
def sectionHamiltonian : sectionSpace →ₗ[ℂ] sectionSpace :=
  coordinateEquiv.conj coefficientHamiltonian

theorem sectionHamiltonian_on_coefficients (c : Fin 10 → ℂ) :
    sectionHamiltonian (coordinateEquiv c) = coordinateEquiv (coefficientHamiltonian c) := by
  simp [sectionHamiltonian, LinearEquiv.conj_apply]

def hamiltonianMatrix : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal (fun j => (weight j : ℂ))

theorem hamiltonianMatrix_action (c : Fin 10 → ℂ) :
    hamiltonianMatrix.mulVec c = coefficientHamiltonian c := by
  ext j
  simp [hamiltonianMatrix, coefficientHamiltonian, Matrix.mulVec, dotProduct,
    Matrix.diagonal, ite_mul]

/-- The SAME diagonal weights act after the baseline's kernel-derived feature
normalization. Thus the Hermitian matrix uses that feature metric as well. -/
theorem feature_hamiltonian (c : Fin 10 → ℂ) (j : Fin 10) :
    Drk.FPL.CompactCubicQuotientMetric.feature (coefficientHamiltonian c) j =
      (weight j : ℂ) * Drk.FPL.CompactCubicQuotientMetric.feature c j := by
  change ((weight j : ℂ) * c j) / _ = (weight j : ℂ) * (c j / _)
  exact mul_div_assoc _ _ _

theorem hamiltonianMatrix_hermitian : hamiltonianMatrix.IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hamiltonianMatrix, Matrix.conjTranspose_apply]
  · simp [hamiltonianMatrix, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem hamiltonian_characteristic (lambda : ℂ) :
    (lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - hamiltonianMatrix).det =
      lambda^2 * (lambda^2 - 1)^2 * (lambda^2 - 4) * (lambda^2 - 9) := by
  have hd : lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - hamiltonianMatrix =
      Matrix.diagonal (fun j => lambda - (weight j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hamiltonianMatrix]
    · simp [hamiltonianMatrix, hij]
  rw [hd, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ, weight, firstDegree, secondDegree]
  ring

def quarterInverse (z : Vec) : Vec := ![-Complex.I * z 0, Complex.I * z 1]

def quarterPhase (j : Fin 10) : ℂ :=
  (-Complex.I)^firstDegree j * Complex.I^secondDegree j

/-- Calculate the return on each actual monomial, before any matrix is formed. -/
theorem monomial_quarter_pullback (j : Fin 10) (z : Vec) :
    monomial j (quarterInverse z) = quarterPhase j * monomial j z := by
  simp [monomial, quarterInverse, quarterPhase, mul_pow]
  ring

def coefficientQuarter : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c j := quarterPhase j * c j
  map_add' c d := by ext j; simp [mul_add]
  map_smul' a c := by ext j; simp [mul_left_comm]

def sectionQuarter : sectionSpace →ₗ[ℂ] sectionSpace :=
  coordinateEquiv.conj coefficientQuarter

theorem synthesis_quarter_pullback (c : Fin 10 → ℂ) (z : Vec) :
    synthesis (coefficientQuarter c) z = synthesis c (quarterInverse z) := by
  simp only [synthesis_apply, monomial_quarter_pullback]
  apply Finset.sum_congr rfl
  intro j _
  change quarterPhase j * c j * monomial j z = c j * (quarterPhase j * monomial j z)
  ring

theorem sectionQuarter_on_coefficients (c : Fin 10 → ℂ) :
    sectionQuarter (coordinateEquiv c) = coordinateEquiv (coefficientQuarter c) := by
  simp [sectionQuarter, LinearEquiv.conj_apply]

theorem sectionQuarter_actual_pullback (f : sectionSpace) (z : Vec) :
    (sectionQuarter f : Vec → ℂ) z = (f : Vec → ℂ) (quarterInverse z) := by
  obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
  rw [sectionQuarter_on_coefficients]
  exact synthesis_quarter_pullback c z

theorem quarterPhase_four (j : Fin 10) : quarterPhase j ^ 4 = 1 := by
  have hneg : (-Complex.I)^4 = 1 := by
    calc
      (-Complex.I)^4 = Complex.I^4 := by ring
      _ = 1 := Complex.I_pow_four
  calc
    quarterPhase j ^ 4 = ((-Complex.I)^4)^firstDegree j *
        (Complex.I^4)^secondDegree j := by
      rw [quarterPhase, mul_pow]
      congr 1 <;> rw [← pow_mul, Nat.mul_comm _ 4, pow_mul]
    _ = 1 := by rw [hneg, Complex.I_pow_four]; simp

theorem coefficientQuarter_four (c : Fin 10 → ℂ) :
    coefficientQuarter (coefficientQuarter (coefficientQuarter (coefficientQuarter c))) = c := by
  ext j
  change quarterPhase j * (quarterPhase j * (quarterPhase j * (quarterPhase j * c j))) = c j
  calc
    _ = quarterPhase j ^ 4 * c j := by ring
    _ = c j := by rw [quarterPhase_four, one_mul]

theorem sectionQuarter_four (f : sectionSpace) :
    sectionQuarter (sectionQuarter (sectionQuarter (sectionQuarter f))) = f := by
  obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
  simp only [sectionQuarter_on_coefficients, coefficientQuarter_four]

/-- Finite periodization under the actual four-event section return. -/
def returnAverage (f : sectionSpace) : sectionSpace :=
  (1 / 4 : ℂ) • (f + sectionQuarter f + sectionQuarter (sectionQuarter f) +
    sectionQuarter (sectionQuarter (sectionQuarter f)))

theorem returnAverage_fixed (f : sectionSpace) :
    sectionQuarter (returnAverage f) = returnAverage f := by
  simp only [returnAverage, map_smul, map_add, sectionQuarter_four]
  congr 1
  abel

theorem returnAverage_of_fixed (f : sectionSpace) (hf : sectionQuarter f = f) :
    returnAverage f = f := by
  simp only [returnAverage, hf]
  module

theorem returnAverage_idempotent (f : sectionSpace) :
    returnAverage (returnAverage f) = returnAverage f :=
  returnAverage_of_fixed _ (returnAverage_fixed f)

theorem returnAverage_eq_iff_fixed (f : sectionSpace) :
    returnAverage f = f ↔ sectionQuarter f = f := by
  constructor
  · intro h
    calc
      sectionQuarter f = sectionQuarter (returnAverage f) := congrArg sectionQuarter h.symm
      _ = returnAverage f := returnAverage_fixed f
      _ = f := h
  · exact returnAverage_of_fixed f

def quarterMatrix : Matrix (Fin 10) (Fin 10) ℂ := Matrix.diagonal quarterPhase

theorem quarterMatrix_action (c : Fin 10 → ℂ) :
    quarterMatrix.mulVec c = coefficientQuarter c := by
  ext j
  simp [quarterMatrix, coefficientQuarter, Matrix.mulVec, dotProduct,
    Matrix.diagonal, ite_mul]

theorem quarter_characteristic (lambda : ℂ) :
    (lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - quarterMatrix).det =
      (lambda^2 - 1)^2 * (lambda^2 + 1)^3 := by
  have hd : lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - quarterMatrix =
      Matrix.diagonal (fun j => lambda - quarterPhase j) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [quarterMatrix]
    · simp [quarterMatrix, hij]
  rw [hd, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ, quarterPhase, firstDegree, secondDegree, Complex.I_sq]
  ring_nf
  norm_num [Complex.I_pow_eq_pow_mod, Complex.I_sq]
  simp [Complex.I_sq, Complex.I_pow_three]
  ring

end HilbertPolya.CompactReturnSpectrum
