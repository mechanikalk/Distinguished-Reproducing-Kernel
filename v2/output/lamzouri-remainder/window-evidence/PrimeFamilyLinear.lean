import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The conjugate family in the basis (1,δ), δ² = −3

Polynomial formulas work over commutative rings including the finite
3-power levels. The norm of P must be a unit for cancellation. The
denominator of the conjugate is inverted only in the final field section.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def D (K : Type*) [CommRing K] : Mat K := !![0,-3;1,0]
def S (K : Type*) [CommRing K] : Mat K := !![1,0;0,-1]

section Ring
variable {K : Type*} [CommRing K]

def P (x y : K) : Mat K := !![x,-3*y;y,x]
def G (a b : K) : Mat K := !![1-3*b,3*a;a,1+3*b]
def qNorm (a b : K) := a^2 + 3*b^2
def den (a b : K) := 1 - 3*qNorm a b
def num (a b : K) : Mat K :=
  !![6*a, -3*(1+3*qNorm a b)+18*b; 1+3*qNorm a b+6*b, -6*a]

def actionA (x y a b : K) := (x^2-3*y^2)*a - 6*x*y*b
def actionB (x y a b : K) := 2*x*y*a + (x^2-3*y^2)*b

theorem P_formula (x y : K) : P x y = x • (1 : Mat K) + y • D K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,D]
  ring

theorem G_formula (a b : K) : G a b = 1 + D K * P a b * S K := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [G,P,D,S]
  ring

theorem P_det (x y : K) : (P x y).det = qNorm x y := by
  simp [P,Matrix.det_fin_two,qNorm]
  ring

theorem G_det (a b : K) : (G a b).det = den a b := by
  simp [G,Matrix.det_fin_two,den,qNorm]
  ring

theorem G_adj (a b : K) : (G a b).adjugate = G (-a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G,Matrix.adjugate_fin_two]
  ring

theorem G_conjugate (a b : K) : G a b * D K * (G a b).adjugate = num a b := by
  rw [G_adj]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [G,D,num,qNorm] <;> ring

/-- Clearing denominators, the correction is a multiple of six. -/
theorem num_difference (a b : K) :
    num a b - den a b • D K =
      (6:K) • (!![a,3*b-3*qNorm a b; b+qNorm a b,-a] : Mat K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,den,num] <;> ring

theorem num_square (a b : K) :
    (num a b)^2 = (-3 * (den a b)^2) • (1 : Mat K) := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [num,den,qNorm] <;> ring

theorem P_commutes (x y : K) : P x y * D K = D K * P x y := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [D,P] <;> ring

theorem action_norm (x y a b : K) :
    qNorm (actionA x y a b) (actionB x y a b) = (qNorm x y)^2 * qNorm a b := by
  unfold qNorm actionA actionB
  ring

variable {x y a b a' b' : K}

theorem den_invariant (hu : IsUnit (qNorm x y))
    (ha : qNorm x y * a' = actionA x y a b)
    (hb : qNorm x y * b' = actionB x y a b) : den a' b' = den a b := by
  have hn : qNorm a' b' = qNorm a b := by
    apply (hu.pow 2).mul_left_cancel
    rw [← action_norm x y a b, ← ha, ← hb]
    unfold qNorm
    ring
  rw [den,den,hn]

/-- Multiplication by x+yδ transports the parameter by the quotient
of x+yδ and x−yδ. The two hypotheses are its cleared coordinates. -/
theorem G_equivariant (hu : IsUnit (qNorm x y))
    (ha : qNorm x y * a' = actionA x y a b)
    (hb : qNorm x y * b' = actionB x y a b) :
    P x y * G a b = G a' b' * P x y := by
  have h₁ : x*a'+3*y*b' = x*a-3*y*b := by
    apply hu.mul_left_cancel
    unfold qNorm actionA actionB at *
    linear_combination x*ha + 3*y*hb
  have h₂ : x*b'-y*a' = x*b+y*a := by
    apply hu.mul_left_cancel
    unfold qNorm actionA actionB at *
    linear_combination x*hb - y*ha
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [P,G]
  · linear_combination 3*h₂
  · linear_combination -3*h₁
  · linear_combination -h₁
  · linear_combination -3*h₂

theorem num_equivariant (hu : IsUnit (qNorm x y))
    (ha : qNorm x y * a' = actionA x y a b)
    (hb : qNorm x y * b' = actionB x y a b) :
    P x y * num a b = num a' b' * P x y := by
  have h := G_equivariant hu ha hb
  have hneg : P x y * G (-a) (-b) = G (-a') (-b') * P x y := by
    apply G_equivariant hu
    · rw [mul_neg,ha]
      unfold actionA
      ring
    · rw [mul_neg,hb]
      unfold actionB
      ring
  rw [← G_conjugate, ← G_conjugate, G_adj, G_adj, ← mul_assoc, ← mul_assoc, h,
    mul_assoc (G a' b'), P_commutes, ← mul_assoc, mul_assoc, hneg, ← mul_assoc]

end Ring

section Field
variable {K : Type*} [Field K]

def normalized (a b : K) := (den a b)⁻¹ • num a b
def cubic (a b : K) := (2 : K)⁻¹ • (normalized a b - 1)

theorem normalized_conjugate (a b : K) (hd : den a b ≠ 0) :
    ∃ H : Mat K, G a b * H = 1 ∧ H * G a b = 1 ∧
      normalized a b = G a b * D K * H := by
  refine ⟨(den a b)⁻¹ • (G a b).adjugate, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, G_det, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, G_det, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [Matrix.mul_smul, G_conjugate, normalized]

theorem normalized_square (a b : K) (hd : den a b ≠ 0) :
    (normalized a b)^2 = (-3 : K) • (1 : Mat K) := by
  unfold normalized
  rw [sq,Matrix.smul_mul, Matrix.mul_smul, ← sq, num_square, smul_smul, smul_smul]
  congr 1
  rw [← sq, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hd), mul_one]

theorem normalized_equivariant (x y a b : K) (hp : qNorm x y ≠ 0) :
    let a' := actionA x y a b / qNorm x y
    let b' := actionB x y a b / qNorm x y
    den a' b' = den a b ∧ P x y * normalized a b = normalized a' b' * P x y := by
  have hu := isUnit_iff_ne_zero.mpr hp
  have ha := mul_div_cancel₀ (actionA x y a b) hp
  have hb := mul_div_cancel₀ (actionB x y a b) hp
  have h := den_invariant hu ha hb
  refine ⟨h,?_⟩
  dsimp only [normalized]
  rw [Matrix.mul_smul, Matrix.smul_mul, h, num_equivariant hu ha hb]

theorem normalized_of_cubic (a b : K) (h2 : (2:K) ≠ 0) :
    (2:K) • cubic a b + 1 = normalized a b := by
  rw [cubic,smul_smul,mul_inv_cancel₀ h2,one_smul,sub_add_cancel]

theorem cubic_identity (a b : K) (hd : den a b ≠ 0) (h2 : (2:K) ≠ 0) :
    (cubic a b)^2 + cubic a b + 1 = 0 := by
  have he := normalized_square a b hd
  rw [← normalized_of_cubic a b h2, sq, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, one_mul, mul_one] at he
  apply (smul_right_injective (mul_ne_zero h2 h2) (M := Mat K))
  dsimp only
  rw [smul_zero,smul_add,smul_add,sq]
  rw [← sub_eq_zero] at he
  convert he using 1
  simp only [← smul_smul, two_smul, neg_smul, show (3:K) = 2+1 by ring, add_smul, one_smul]
  abel

end Field
end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.P_formula
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.G_formula
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.P_det
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.G_det
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.G_adj
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.G_conjugate
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.num_difference
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.num_square
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.P_commutes
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.action_norm
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.den_invariant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.G_equivariant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.num_equivariant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.normalized_conjugate
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.normalized_square
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.normalized_equivariant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.normalized_of_cubic
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.cubic_identity
