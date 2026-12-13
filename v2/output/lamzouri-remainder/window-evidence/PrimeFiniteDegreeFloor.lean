import PrimeJacobianClassification

/-!
# Degree obstruction for either finite order-three action

On rational points u+vπ acts via the residue of r=u+v. The argument below
allows arbitrary integral representatives and either root. It does not
identify either scalar. The norm is a geometric degree under the usual
identification of the ordinary endomorphism ring with ℤ[π].
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- No integer representative satisfying the cyclotomic congruence can
give a positive multiple of n smaller than 4n. -/
theorem scalar_cyclotomic_floor (r : ℤ)
    (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0) :
    4*(nR:ℤ) ≤ r^2+r+1 := by
  have hd : (nR:ℤ) ∣ r^2+r+1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hr
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < (nR:ℤ) := by decide +kernel
  have hk0 : 0 < k := by
    have hpos : 0 < r^2+r+1 := by nlinarith [sq_nonneg (2*r+1)]
    rw [hk] at hpos
    exact pos_of_mul_pos_right hpos hp.le
  by_cases hl : 4 ≤ k
  · rw [hk, mul_comm (4:ℤ)]
    exact mul_le_mul_of_nonneg_left hl hp.le
  have hs : IsSquare (4*(nR:ℤ)*k - 3) := by
    refine ⟨2*r+1, ?_⟩
    linear_combination -4*hk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
    exact False.elim ((by decide +kernel : ¬ IsSquare _) hs)

/-- Completing a square around the rational scalar gives a bound uniform
in the Frobenius coefficient. -/
theorem norm_controls_restriction (u v : ℤ) :
    15*(u+v)^2 ≤ 16*frobeniusNorm u v := by
  have hid : 16*frobeniusNorm u v - 15*(u+v)^2 =
      (u+v+8*(t-2)*v)^2 + (16*(nR:ℤ)-64*(t-2)^2)*v^2 := by
    unfold frobeniusNorm t
    ring
  have hp : 0 ≤ 16*(nR:ℤ)-64*(t-2)^2 := by decide +kernel
  rw [← sub_nonneg, hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hp (sq_nonneg _))

/-- Every element of the CM order that restricts to either order-three
action on the finite point group has norm strictly greater than 3n. -/
theorem finite_degree_floor (u v : ℤ)
    (hr : ((u+v:ℤ) : ZMod nR)^2 + ((u+v:ℤ) : ZMod nR) + 1 = 0) :
    3*(nR:ℤ) < frobeniusNorm u v := by
  have hf := scalar_cyclotomic_floor (u+v) hr
  have h₁ : 32*(nR:ℤ) ≤ 9*(u+v)^2 + 24 := by
    nlinarith [sq_nonneg (u+v-4)]
  have h₂ := norm_controls_restriction u v
  have h₃ : 48 < (nR:ℤ) := by decide +kernel
  omega

theorem finite_degree_gt_normFloor (u v : ℤ)
    (hr : ((u+v:ℤ) : ZMod nR)^2 + ((u+v:ℤ) : ZMod nR) + 1 = 0) :
    normFloor < frobeniusNorm u v :=
  lt_trans (by decide +kernel : normFloor < 3*(nR:ℤ)) (finite_degree_floor u v hr)

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.scalar_cyclotomic_floor
#print axioms CompactDualSpectrum.GridComparison.P256.norm_controls_restriction
#print axioms CompactDualSpectrum.GridComparison.P256.finite_degree_floor
#print axioms CompactDualSpectrum.GridComparison.P256.finite_degree_gt_normFloor
