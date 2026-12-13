import PrimeK3CM
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Which symmetries of the nine flexes can be rational?

Frobenius has characteristic polynomial (X+1)² modulo three. Its action
cannot be scalar, since that would force the determinant of π+1 to
vanish modulo nine. In a Jordan basis, the full centralizer of invertible
matrices consists of just three operators and their negatives.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

abbrev Mat3 := Matrix (Fin 2) (Fin 2) (ZMod 3)

theorem frobenius_residues :
    (t : ZMod 3) = 1 ∧ (pR : ZMod 3) = 1 ∧
    ((pR : ℤ) + 1 + t) % 9 = 3 ∧ ((pR : ℤ) + 1 - t) % 3 = 1 :=
  by decide +kernel

/-- The determinant condition is an explicit input from the action on
the 3-adic Tate module. -/
theorem not_negative_identity {A : Type*} [Ring A] (π : A)
    (hdet : π = -1 → (9 : ℤ) ∣ (pR : ℤ) + 1 + t) : π ≠ -1 := by
  intro h
  exact (by decide +kernel : ¬(9 : ℤ) ∣ (pR : ℤ) + 1 + t) (hdet h)

/-- Every nonscalar Frobenius with these residues gives a genuine
order-three operator on the 3-torsion, in either orientation. -/
theorem signed_frobenius {A : Type*} [Ring A] [CharP A 3] (π : A)
    (hπ : π^2 - (t : A)*π + (pR : A) = 0) (hne : π ≠ -1) :
    (-π)^2 + (-π) + 1 = 0 ∧ (-π)^2 = π-1 ∧ (-π)^3 = 1 ∧ (-π) ≠ 1 := by
  have ht : (t : A) = 1 := by
    simpa only [map_intCast, map_one] using
      congrArg (ZMod.castHom (by decide : 3 ∣ 3) A) frobenius_residues.1
  have hp : (pR : A) = 1 := by
    simpa only [map_natCast, map_one] using
      congrArg (ZMod.castHom (by decide : 3 ∣ 3) A) frobenius_residues.2.1
  rw [ht, hp, one_mul] at hπ
  have hs : (-π)^2 = π-1 := by
    rw [neg_sq]
    exact sub_eq_zero.mp ((show π^2 - (π-1) = π^2 - π + 1 by abel).trans hπ)
  refine ⟨by rw [hs]; abel, hs, ?_, ?_⟩
  · rw [pow_succ, hs, mul_neg, sub_mul, ← sq, one_mul]
    exact neg_eq_iff_add_eq_zero.mpr hπ
  · exact fun h => hne (neg_eq_iff_eq_neg.mp h)

/-- A Jordan representative for minus Frobenius. -/
def turn : Mat3 := !![1,-1; 0,1]

theorem turn_relations : turn^3 = 1 ∧ turn ≠ 1 ∧ turn^2 ≠ 1 ∧ turn^2 ≠ turn := by
  decide +kernel

/-- Over the three-element field an invertible map commuting with
Frobenius is one of the six signed powers. -/
theorem centralizer (M : Mat3) (hc : M * (-turn) = (-turn) * M) (hu : M.det ≠ 0) :
    M = 1 ∨ M = -1 ∨ M = turn ∨ M = -turn ∨ M = turn^2 ∨ M = -(turn^2) := by
  have hall : ∀ a b c d : ZMod 3,
      let N : Mat3 := !![a,b; c,d]
      N * (-turn) = (-turn) * N → a*d - b*c ≠ 0 →
      N = 1 ∨ N = -1 ∨ N = turn ∨ N = -turn ∨ N = turn^2 ∨ N = -(turn^2) := by
    decide +kernel
  have he : M = !![M 0 0,M 0 1; M 1 0,M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_fin_two] at hu
  have h := hall (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  dsimp only at h
  rw [← he] at h
  exact h hc hu

/-- The parameter map records which fiber a projective identification
uses. Changing the sign fixes that fiber. The two finite partners
therefore exhaust the possibilities after the identity fiber. -/
theorem at_most_three {L : Type*} (fiber : Mat3 → L)
    (hs : ∀ M, fiber (-M) = fiber M) (M : Mat3)
    (hc : M * (-turn) = (-turn) * M) (hu : M.det ≠ 0) :
    fiber M = fiber 1 ∨ fiber M = fiber turn ∨ fiber M = fiber (turn^2) := by
  rcases centralizer M hc hu with h|h|h|h|h|h <;> rw [h] <;> simp [hs]

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frobenius_residues
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.not_negative_identity
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.signed_frobenius
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.turn_relations
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.centralizer
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.at_most_three
