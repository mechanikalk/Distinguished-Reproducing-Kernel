import Concise.HermitianCycles
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The signed three-point Gram identity

Source: `CDI:signed-triangle-and-phase-calculus:theorem:signed-three-point-gram-identity`,
`algebraic/compact-dual-invariants/tex/main.tex`, 2730–2745. This uses the actual
Fin 3 Gram matrix and its Mathlib determinant, the source norm-square pair
moduli, and the unsigned normalized triangle from `HermitianCycles`.

Only the three diagonal pairings must be nonzero. Off-diagonal pairings and
the Gram determinant may vanish. Both signs are quantified, and affine
restriction is identified explicitly with the source's Bε pairing. The module
does not encode the result as an internal arithmetic proof-member certificate.
-/

noncomputable section

namespace Concise.GramTriangle

open HermitianCycles

/-- The actual three-point signed Gram matrix, rather than an independently
defined six-term determinant polynomial. -/
def gramMatrix (compact : Bool) (x : Fin 3 → Homogeneous) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => signedHermitian compact (x i) (x j)

/-- The source pair modulus, with its norm-square numerator and both diagonals. -/
def pairEta (compact : Bool) (x y : Homogeneous) : ℂ :=
  (Complex.normSq (signedHermitian compact x y) : ℂ) /
    (signedHermitian compact x x * signedHermitian compact y y)

def normalizedGramDeterminant (compact : Bool) (x : Fin 3 → Homogeneous) : ℂ :=
  Matrix.det (gramMatrix compact x) /
    (signedHermitian compact (x 0) (x 0) * signedHermitian compact (x 1) (x 1) *
      signedHermitian compact (x 2) (x 2))

theorem gramMatrix_affine (compact : Bool) (u : Fin 3 → Affine) :
    gramMatrix compact (fun i => affineLift (u i)) =
      fun i j => signedDenominator compact (u i) (u j) := by
  funext i j
  exact affine_pairing compact (u i) (u j)

theorem pairEta_affine (compact : Bool) (u v : Affine) :
    pairEta compact (affineLift u) (affineLift v) =
      (Complex.normSq (signedDenominator compact u v) : ℂ) /
        (signedDenominator compact u u * signedDenominator compact v v) := by
  simp only [pairEta, affine_pairing]

theorem normalizedGramDeterminant_affine (compact : Bool) (u : Fin 3 → Affine) :
    normalizedGramDeterminant compact (fun i => affineLift (u i)) =
      Matrix.det (fun i j => signedDenominator compact (u i) (u j)) /
        (signedDenominator compact (u 0) (u 0) * signedDenominator compact (u 1) (u 1) *
          signedDenominator compact (u 2) (u 2)) := by
  simp only [normalizedGramDeterminant, gramMatrix_affine, affine_pairing]

/-- The first displayed formula in CDI 2730–2745. -/
theorem normalized_gram_identity (compact : Bool) (x : Fin 3 → Homogeneous)
    (hdomain : TriangleDomain compact (x 0) (x 1) (x 2)) :
    normalizedGramDeterminant compact x =
      1 - pairEta compact (x 0) (x 1) - pairEta compact (x 1) (x 2) -
        pairEta compact (x 2) (x 0) + omega compact (x 0) (x 1) (x 2) +
        star (omega compact (x 0) (x 1) (x 2)) := by
  have hd0 := hdomain.1
  have hd1 := hdomain.2.1
  have hd2 := hdomain.2.2
  unfold normalizedGramDeterminant pairEta omega
    Drk.FPL.KernelTriplePhase.normalizedTriple Drk.FPL.KernelTriplePhase.triple
  rw [Matrix.det_fin_three]
  simp only [gramMatrix, Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
    star_div₀, star_mul, ← signedHermitian_swap]
  field_simp [hd0, hd1, hd2]
  ring

/-- The equivalent real-part formula in the same source theorem. -/
theorem normalized_gram_identity_realPart (compact : Bool) (x : Fin 3 → Homogeneous)
    (hdomain : TriangleDomain compact (x 0) (x 1) (x 2)) :
    normalizedGramDeterminant compact x =
      1 - pairEta compact (x 0) (x 1) - pairEta compact (x 1) (x 2) -
        pairEta compact (x 2) (x 0) + 2 * ((omega compact (x 0) (x 1) (x 2)).re : ℂ) := by
  rw [normalized_gram_identity compact x hdomain, add_assoc,
    Complex.star_def, Complex.add_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Both clauses of the entire named source assertion. No nonzero determinant
or off-diagonal condition is added to the three source diagonal conditions. -/
theorem signed_three_point_gram_identity (compact : Bool) (x : Fin 3 → Homogeneous)
    (hdomain : TriangleDomain compact (x 0) (x 1) (x 2)) :
    (normalizedGramDeterminant compact x =
      1 - pairEta compact (x 0) (x 1) - pairEta compact (x 1) (x 2) -
        pairEta compact (x 2) (x 0) + omega compact (x 0) (x 1) (x 2) +
        star (omega compact (x 0) (x 1) (x 2))) ∧
    (normalizedGramDeterminant compact x =
      1 - pairEta compact (x 0) (x 1) - pairEta compact (x 1) (x 2) -
        pairEta compact (x 2) (x 0) + 2 * ((omega compact (x 0) (x 1) (x 2)).re : ℂ)) :=
  ⟨normalized_gram_identity compact x hdomain,
    normalized_gram_identity_realPart compact x hdomain⟩

end Concise.GramTriangle
