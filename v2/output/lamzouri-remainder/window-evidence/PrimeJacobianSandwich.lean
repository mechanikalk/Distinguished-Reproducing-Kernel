import PrimeJacobianSharp

/-!
# Rotating between a projection and its polarized dual

The input consists of the two-by-two Gram matrix and the rotation matrix.
Write π for Frobenius with trace t and norm p. For a row (a,b) with
a = u+vπ and b = w+sπ the dual column uses conjugate coefficients.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- Constant coefficient of the rotated composition. -/
def compConst (u v w s : ℤ) : ℤ :=
  -frobeniusNorm u v - frobeniusNorm w s + u*w + t*u*s + (pR : ℤ)*v*s -
    t*projectionDet u v w s

/-- Coefficient of π in the rotated composition. -/
def compPi (u v w s : ℤ) : ℤ := 3*projectionDet u v w s

def compNorm (u v w s : ℤ) : ℤ := frobeniusNorm (compConst u v w s) (compPi u v w s)

set_option maxHeartbeats 1200000 in
/-- The two formulas are the products of (a,b) and (−b,a−b), respectively,
with the same Gram matrix times the conjugate column. -/
theorem cm_matched {K : Type*} [Field K] [CharZero K] (π : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (u v w s : ℤ) :
    let a := (u:K)+(v:K)*π
    let b := (w:K)+(s:K)*π
    let ac := (u:K)+(v:K)*((t:K)-π)
    let bc := (w:K)+(s:K)*((t:K)-π)
    a*(2*ac-bc) + b*(2*bc-ac) = (projectionSize u v w s : K) ∧
    -b*(2*ac-bc) + (a-b)*(2*bc-ac) = (compConst u v w s : K) + (compPi u v w s : K)*π := by
  dsimp only
  unfold compConst compPi projectionSize projectionDet frobeniusNorm
  push_cast
  constructor
  · linear_combination -2*((v:K)^2 - (v:K)*s + (s:K)^2)*hπ
  · linear_combination ((v:K)^2 - (v:K)*s + (s:K)^2)*hπ

theorem comp_trace (u v w s : ℤ) :
    2*compConst u v w s + t*compPi u v w s = -projectionSize u v w s := by
  unfold compConst compPi projectionSize projectionDet frobeniusNorm
  ring

theorem comp_norm_identity (u v w s : ℤ) :
    4*compNorm u v w s =
      projectionSize u v w s ^ 2 + 9*absDisc*projectionDet u v w s ^ 2 := by
  rw [compNorm, norm_identity, comp_trace, compPi]
  ring

theorem comp_norm_lower (u v w s : ℤ) (h : compPi u v w s ≠ 0) :
    normFloor^2 + 10*normFloor - 2 ≤ compNorm u v w s := by
  have hk : projectionDet u v w s ≠ 0 := fun he => h (by rw [compPi, he, mul_zero])
  have hle := compression_lower u v w s hk
  rw [← comp_norm_identity] at hle
  omega

/-- The minimum is attained by the weights 1 and ω, where
ω = π − (t−1)/2. The composition is 1 − M − 3ω. -/
theorem comp_norm_attained :
    let w := -(t-1)/2
    compConst 1 0 w 1 = 1 - normFloor - 3*w ∧
    compPi 1 0 w 1 = -3 ∧
    compNorm 1 0 w 1 = normFloor^2 + 10*normFloor - 2 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- The gap between d² and the norm of the composition is three times
the norm of a²−ab+b², represented in the basis (1,π). -/
theorem comp_norm_gap (u v w s : ℤ) :
    let h := v^2-v*s+s^2
    let r := u^2-u*w+w^2-(pR:ℤ)*h
    let z := 2*u*v-u*s-w*v+2*w*s+t*h
    projectionSize u v w s ^ 2 - compNorm u v w s = 3*frobeniusNorm r z := by
  dsimp only
  unfold projectionSize compNorm compPi compConst projectionDet frobeniusNorm
  ring

private theorem frobeniusNorm_nonneg (u v : ℤ) : 0 ≤ frobeniusNorm u v := by
  have h := norm_identity u v
  have h₂ := mul_nonneg (by decide +kernel : 0 ≤ absDisc) (sq_nonneg v)
  have h₁ := sq_nonneg (2*u + t*v)
  omega

/-- Normalizing the dual by the row degree cannot give a norm-one element. -/
theorem comp_strict_gap (u v w s : ℤ) (hd : projectionSize u v w s ≠ 0) :
    compNorm u v w s < projectionSize u v w s ^ 2 := by
  have h := comp_norm_gap u v w s
  dsimp only at h
  have hle : 0 ≤ projectionSize u v w s ^ 2 - compNorm u v w s := by
    rw [h]
    exact mul_nonneg (by decide) (frobeniusNorm_nonneg _ _)
  by_contra! he
  have h₁ := comp_norm_identity u v w s
  have heq : compNorm u v w s = projectionSize u v w s ^ 2 := by omega
  rw [heq] at h₁
  have hc : projectionSize u v w s ^ 2 = 3*absDisc*projectionDet u v w s ^ 2 := by linarith
  have hk : projectionDet u v w s ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at hc
    exact hd (sq_eq_zero_iff.mp hc)
  apply cm_three_disc_nonsquare
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(projectionSize u v w s : ℚ) / (projectionDet u v w s : ℚ), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (Int.cast_ne_zero.mpr hk))]
  exact_mod_cast hc.symm

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.cm_matched
#print axioms CompactDualSpectrum.GridComparison.P256.comp_trace
#print axioms CompactDualSpectrum.GridComparison.P256.comp_norm_identity
#print axioms CompactDualSpectrum.GridComparison.P256.comp_norm_lower
#print axioms CompactDualSpectrum.GridComparison.P256.comp_norm_attained
#print axioms CompactDualSpectrum.GridComparison.P256.comp_norm_gap
#print axioms CompactDualSpectrum.GridComparison.P256.comp_strict_gap
