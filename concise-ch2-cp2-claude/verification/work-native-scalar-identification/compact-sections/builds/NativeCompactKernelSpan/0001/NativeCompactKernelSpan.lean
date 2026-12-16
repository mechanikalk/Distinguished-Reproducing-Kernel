import NativeCompactInterpolation

/-! Explicit finite spanning rows for the reconstructed compact cubic section
space. Every coefficient vector is synthesized by ten rows at the actual
interior rational probes; no spanning or dimension hypothesis is supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCompactKernelSpan
open NativeGaussianRational (Scalar)
open NativeGaussianScalarAlgebra (star star_mul star_one)
open NativeCompactSectionCore
open NativeCompactInterpolation

def coefficientMatrix : Matrix := fun i j => kernelCoefficients (probe j) i

def coefficientInverse : Matrix :=
  fun i j => interpolationMatrix j i / weights j

theorem probe_monomial_real (p i : Fin 10) : star (monomial (probe p) i) = monomial (probe p) i := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [monomial,vec10,probe,star_mul,star_one,NativeGaussianRational.star_ofRat]

theorem coefficientMatrix_entry (i j : Fin 10) :
    coefficientMatrix i j = weights i * evaluationMatrix j i := by
  simp only [coefficientMatrix,kernelCoefficients,probe_monomial_real,evaluationMatrix]

theorem coefficient_product (i j : Fin 10) :
    matrixMul coefficientMatrix coefficientInverse i j =
      weights i * matrixMul evaluationMatrix interpolationMatrix j i / weights j := by
  simp only [matrixMul,coefficientMatrix_entry,coefficientInverse,sum10]
  grind

theorem coefficient_inverse : matrixMul coefficientMatrix coefficientInverse = identityMatrix := by
  funext i j
  rw [coefficient_product,interpolation_right_inverse]
  by_cases h : i = j
  · subst j
    have hw := NativeGaussianRational.mul_inv_cancel (weights_nonzero i)
    simp only [identityMatrix,if_pos rfl]
    grind
  · have hji : j ≠ i := fun q => h q.symm
    simp only [identityMatrix,if_neg h,if_neg hji]
    grind

def rowsAtProbes (a : Vector) : List Row :=
  [(a 0,probe 0),(a 1,probe 1),(a 2,probe 2),(a 3,probe 3),(a 4,probe 4),
   (a 5,probe 5),(a 6,probe 6),(a 7,probe 7),(a 8,probe 8),(a 9,probe 9)]

def quoteRows (c : Vector) : List Row := rowsAtProbes (matrixAction coefficientInverse c)

theorem rowsAtProbes_coefficients (a : Vector) :
    rowCoefficients (rowsAtProbes a) = matrixAction coefficientMatrix a := by
  funext i
  simp only [rowsAtProbes,rowCoefficients,vectorAdd,vectorScale,vectorZero,
    matrixAction,coefficientMatrix,sum10]
  grind

/-- An explicit ten-row representative for every coefficient vector. -/
theorem quoteRows_coefficients (c : Vector) : rowCoefficients (quoteRows c) = c := by
  rw [quoteRows,rowsAtProbes_coefficients,← matrixAction_mul,coefficient_inverse,identityMatrix_action]

theorem quoteRows_section (c : Vector) (z : NativeDatumPointGeometry.Point) :
    NativeJointGenericSentence.rowsSection (Index := Unit) NativeDatumPointGeometry.scalarOps true (quoteRows c) z = synthesis c z := by
  rw [rows_expansion,quoteRows_coefficients]

theorem quoteRows_length (c : Vector) : (quoteRows c).length = 10 := rfl

theorem quoteRows_inside_ball (c : Vector) (r : Row) (h : r ∈ quoteRows c) :
    NativeDatumKernelDomain.Ball r.2 := by
  simp only [quoteRows,rowsAtProbes,List.mem_cons,List.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact probes_inside_ball _

end Concise.NativeCompactKernelSpan
