import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
Finite two- and four-channel matrix algebra with arbitrary scalar entries.
These identities calculate reciprocal return and metric conditions; no
frequency parameter, scattering factor, or arithmetic identification is
assigned to the entries.
-/
noncomputable section
namespace HilbertPolya.FourChannelReturn

open Matrix

/-- A generic reciprocal two-channel matrix. -/
def pairMatrix (c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; d, 0]

theorem pair_characteristic (c d z : ℂ) (hcd : c * d = 1) :
    (diagonal (fun _ : Fin 2 => z ^ 2) - pairMatrix c d).det = z ^ 4 - 1 := by
  simp [pairMatrix, Matrix.det_fin_two]
  linear_combination -hcd

/-- A finite eigenvector for the reciprocal two-channel matrix. -/
def pairEigenvector (c z : ℂ) : Fin 2 → ℂ := ![c, z ^ 2]

theorem pairEigenvector_ne_zero (c z : ℂ) (hc : c ≠ 0) :
    pairEigenvector c z ≠ 0 := by
  intro h
  exact hc (congrFun h 0)

theorem pairEigenvector_matching (c d z : ℂ)
    (hcd : c * d = 1) (hz : z ^ 4 = 1) :
    (pairMatrix c d).mulVec (pairEigenvector c z) =
      z ^ 2 • pairEigenvector c z := by
  ext i
  fin_cases i
  · simp [pairMatrix, pairEigenvector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_comm]
  · simp [pairMatrix, pairEigenvector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc
      d * c = 1 := by simpa [mul_comm] using hcd
      _ = z ^ 2 * z ^ 2 := by rw [← pow_add]; norm_num; exact hz.symm


def cycleMatrix (c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0; 0,0,c,0; 0,0,0,1; d,0,0,0]

theorem cycleMatrix_action (c d : ℂ) (v : Fin 4 → ℂ) :
    (cycleMatrix c d).mulVec v = ![v 1, c * v 2, v 3, d * v 0] := by
  ext i
  fin_cases i <;> simp [cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem cycleMatrix_square (c d : ℂ) :
    cycleMatrix c d ^ 2 = !![0,0,c,0; 0,0,0,c; d,0,0,0; 0,d,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem cycleMatrix_fourth (c d : ℂ) :
    cycleMatrix c d ^ 4 = (c*d) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hp : cycleMatrix c d ^ 4 = cycleMatrix c d ^ 2 * cycleMatrix c d ^ 2 := by
    rw [← pow_add]
  rw [hp, cycleMatrix_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, mul_comm]

theorem cycleMatrix_fourth_eq_one (c d : ℂ) (hcd : c*d = 1) :
    cycleMatrix c d ^ 4 = 1 := by rw [cycleMatrix_fourth, hcd, one_smul]

theorem cycleMatrix_characteristic (c d z : ℂ) :
    (diagonal (fun _ : Fin 4 => z) - cycleMatrix c d).det = z^4-c*d := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    !![z,-1,0,0; 0,z,-c,0; 0,0,z,-1; -d,0,0,z]
  have he : diagonal (fun _ : Fin 4 => z) - cycleMatrix c d = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, cycleMatrix, Matrix.diagonal]
  have h0 : A.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![z,-c,0; 0,z,-1; 0,0,z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : A.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![0,-c,0; 0,z,-1; -d,0,z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  change (-1 : ℂ)^0 * z * _ + (-1 : ℂ)^1 * (-1) * _ +
    (-1 : ℂ)^2 * 0 * _ + (-1 : ℂ)^3 * 0 * _ = _
  norm_num only [pow_zero, pow_one, one_mul, mul_neg, mul_one, neg_neg,
    mul_zero, zero_mul, add_zero]
  rw [h0, h1, Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

def eigenvector (c z : ℂ) : Fin 4 → ℂ := ![c, c*z, z^2, z^3]

theorem eigenvector_ne_zero (c z : ℂ) (hc : c ≠ 0) : eigenvector c z ≠ 0 := by
  intro h
  exact hc (congrFun h 0)

theorem eigenvector_matching (c d z : ℂ) (hz : z^4 = c*d) :
    (cycleMatrix c d).mulVec (eigenvector c z) = z • eigenvector c z := by
  rw [cycleMatrix_action]
  ext i
  fin_cases i <;> simp [eigenvector] <;> try ring
  linear_combination -hz

def normalizedEigenvector (d z : ℂ) : Fin 4 → ℂ := ![1,z,z^2*d,z^3*d]

theorem normalizedEigenvector_matching (c d z : ℂ)
    (hcd : c*d = 1) (hz : z^4 = 1) :
    (cycleMatrix c d).mulVec (normalizedEigenvector d z) =
      z • normalizedEigenvector d z := by
  rw [cycleMatrix_action]
  ext i
  fin_cases i
  · simp [normalizedEigenvector]
  · simp [normalizedEigenvector]
    linear_combination hcd * z^2
  · simp [normalizedEigenvector]
    ring
  · simp [normalizedEigenvector]
    linear_combination -hz * d

def gauge (d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1,1,d,d]

theorem gauge_inverse (c d : ℂ) (hcd : c*d = 1) : gauge d * gauge c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gauge, mul_comm, hcd]

theorem cycleMatrix_gauge (c d : ℂ) (hcd : c*d = 1) :
    cycleMatrix c d = gauge d * cycleMatrix 1 1 * gauge c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gauge, cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four, mul_comm, hcd]

theorem cycleMatrix_unitary (c d : ℂ) (hcd : c*d = 1) (hd : d = star c) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 ∧
      cycleMatrix c d * (cycleMatrix c d).conjTranspose = 1 := by
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    change c * star c = 1
    simpa [hd] using hcd
  have hdd : d * (starRingEnd ℂ) d = 1 := by
    change d * star d = 1
    rw [hd, star_star]
    simpa [hd, mul_comm] using hcd
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, hcc, hdd, mul_comm]

end HilbertPolya.FourChannelReturn
