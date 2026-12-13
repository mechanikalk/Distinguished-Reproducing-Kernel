import PrimeTransportCard
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-!
# Projective completion of P-256 over its own field

The same Weierstrass curve carries both presentations. The additive
equivalence sends each finite pair to [X : Y : 1] and infinity to
[0 : 1 : 0]. No unital map of the field of coefficients into ℂ exists.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open WeierstrassCurve.Projective
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- P-256 in homogeneous Weierstrass coordinates, still over 𝔽ₚ. -/
abbrev projectiveCurve : WeierstrassCurve.Projective P256.F := P256.E.toProjective

theorem projective_equation (P : Fin 3 → P256.F) :
    projectiveCurve.Equation P ↔
    P 1 ^ 2 * P 2 = P 0 ^ 3 - 3 * P 0 * P 2 ^ 2 + (bR : P256.F) * P 2 ^ 3 := by
  rw [equation_iff, sub_eq_zero]
  simp only [projectiveCurve, WeierstrassCurve.toProjective, P256.E, minusThreeCurve,
    zero_mul, add_zero, neg_mul, sub_eq_add_neg]

theorem projective_discriminant : projectiveCurve.Δ ≠ 0 := by
  rw [minusThree_discriminant]
  decide +kernel

/-- The homogeneous equation suffices for every nonzero representative. -/
theorem projective_nonsingular {P : Fin 3 → P256.F} (hp : P ≠ 0) :
    projectiveCurve.Nonsingular P ↔ projectiveCurve.Equation P := by
  by_cases hz : P 2 = 0
  · refine ⟨fun h => h.left, fun h => ?_⟩
    have hx := X_eq_zero_of_Z_eq_zero h hz
    have hy : P 1 ≠ 0 := by
      intro he
      apply hp
      funext i
      fin_cases i
      · exact hx
      · exact he
      · exact hz
    apply (nonsingular_of_Z_eq_zero hz).mpr
    exact ⟨h, Or.inr (by simpa [hx] using pow_ne_zero 2 hy)⟩
  · rw [nonsingular_of_Z_ne_zero hz, equation_of_Z_ne_zero hz]
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
      projective_discriminant).symm

/-- Addition-preserving passage to nonsingular projective point classes. -/
def projectiveCompletion : P256.E.Point ≃+ projectiveCurve.Point :=
  (Point.toAffineAddEquiv projectiveCurve).symm

theorem projective_infinity : (projectiveCompletion 0).point = ⟦![0, 1, 0]⟧ := rfl

theorem projective_finite (X Y : P256.F) (h : P256.E.Nonsingular X Y) :
    (projectiveCompletion (.some X Y h)).point = ⟦![X, Y, 1]⟧ := rfl

/-- Every nonzero representative on the cubic with Z = 0 represents infinity. -/
theorem projective_infinity_unique {P : Fin 3 → P256.F}
    (hp : P ≠ 0) (he : projectiveCurve.Equation P) (hz : P 2 = 0) :
    ⟦P⟧ = (projectiveCompletion 0).point :=
  Quotient.eq.mpr (equiv_zero_of_Z_eq_zero ((projective_nonsingular hp).mpr he) hz)

theorem projective_add (P Q : P256.E.Point) :
    projectiveCompletion (P + Q) = projectiveCompletion P + projectiveCompletion Q :=
  map_add projectiveCompletion P Q

theorem projective_nsmul (k : ℕ) (P : P256.E.Point) :
    projectiveCompletion (k • P) = k • projectiveCompletion P :=
  map_nsmul projectiveCompletion k P

theorem projective_scalar (k : ℤ) (P : P256.E.Point) :
    projectiveCompletion (k • P) = k • projectiveCompletion P :=
  map_zsmul projectiveCompletion k P

theorem projective_card : Nat.card projectiveCurve.Point = nR :=
  (Nat.card_congr projectiveCompletion.symm.toEquiv).trans Transport.card_points

/-- The finite projective model cannot be sent to ℂ by base change of coefficients. -/
theorem no_complex_coefficients : IsEmpty (P256.F →+* ℂ) := by
  constructor
  intro f
  have h := congrArg f (ZMod.natCast_self pR)
  rw [map_natCast, map_zero] at h
  exact p256_field_prime.ne_zero (Nat.cast_eq_zero.mp h)

#print axioms projective_equation
#print axioms projective_nonsingular
#print axioms projectiveCompletion
#print axioms projective_infinity
#print axioms projective_finite
#print axioms projective_infinity_unique
#print axioms projective_add
#print axioms projective_nsmul
#print axioms projective_scalar
#print axioms projective_card
#print axioms no_complex_coefficients

end CompactDualSpectrum.Seventy
