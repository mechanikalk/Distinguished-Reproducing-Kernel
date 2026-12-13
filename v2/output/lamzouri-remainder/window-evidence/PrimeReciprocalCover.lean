import PrimeEndomorphismP256

/-!
# Two projections of the reciprocal cubic cover

These statements check affine equations over a field. The factor d on the
left permits the same formulas for a curve and its quadratic twist. We
restrict to the indicated open charts and make no Jacobian assumptions.
-/

namespace CompactDualSpectrum.ReciprocalCover

variable {K : Type*} [Field K] {b d z w : K}

def cover (b z : K) : K := z^7 + b*z^4 + z
def companion (b u : K) : K := u^3 + b*u^2 + u
def dual (b X : K) : K := X^3 - 2*b*X^2 + (b^2-4)*X

/-- All three rotations of z give the same ordinate on the short cubic. -/
theorem rotated_projection (hz : z ≠ 0) (h : d*w^2 = cover b z)
    {ζ : K} (hζ : ζ^3 = 1) :
    d*(w/z^2)^2 = cubicTrace (gaussianPair (ζ*z)) + b := by
  have hζ0 : ζ ≠ 0 := by intro e; simp [e] at hζ
  rw [cubicTrace_pair (mul_ne_zero hζ0 hz), mul_pow, hζ, one_mul,
    div_pow, ← mul_div_assoc, h, cover, gaussianPair]
  field_simp
  ring

/-- The companion projection is invariant under the rotation
of the cover sending (z,w) to (ζz,ζ²w). -/
theorem companion_projection (h : d*w^2 = cover b z) :
    d*(z*w)^2 = companion b (z^3) := by
  unfold companion
  rw [mul_pow, mul_left_comm, h, cover]
  ring

theorem rotation_on_cover {ζ : K} (hζ : ζ^3 = 1) (h : d*w^2 = cover b z) :
    d*(ζ^2*w)^2 = cover b (ζ*z) ∧
      (ζ*z)^3 = z^3 ∧ (ζ*z)*(ζ^2*w) = z*w := by
  have h4 : ζ^4 = ζ := by rw [pow_succ, hζ, one_mul]
  have h7 : ζ^7 = ζ := by rw [show (7 : ℕ) = 4+3 from rfl, pow_add, h4, hζ, mul_one]
  refine ⟨?_, by rw [mul_pow, hζ, one_mul], ?_⟩
  · rw [mul_pow, mul_left_comm, h, ← pow_mul, cover, cover]
    simp only [mul_pow, show 2*2 = (4 : ℕ) from rfl, h4, h7]
    ring
  · linear_combination z*w*hζ

/-- The second projection records the product of the two discriminants. -/
theorem joint_projection (hz : z ≠ 0) (h : d*w^2 = cover b z) :
    d*((z-z⁻¹)*(w/z^2))^2 =
      ((gaussianPair z)^2-4)*(cubicTrace (gaussianPair z) + b) := by
  have he := rotated_projection hz h (one_pow 3)
  rw [one_mul] at he
  rw [mul_pow, mul_left_comm, he]
  congr 1
  unfold gaussianPair
  field_simp
  ring

/-- The joint curve maps to the second companion cubic. -/
theorem joint_to_dual {x W : K}
    (h : d*W^2 = (x^2-4)*(cubicTrace x + b)) :
    d*((x^2-1)*W)^2 = dual b (cubicTrace x + b) := by
  rw [mul_pow, mul_left_comm, h]
  unfold dual cubicTrace
  ring

/-- The companion has the same target, using its nonzero u chart. -/
theorem companion_to_dual {u v : K} (hu : u ≠ 0) (h : d*v^2 = companion b u) :
    d*((1-(u⁻¹)^2)*v)^2 = dual b (gaussianPair u + b) := by
  rw [mul_pow, mul_left_comm, h, dual, companion, gaussianPair]
  field_simp
  ring

/-- Both paths from the cover agree on each coordinate. -/
theorem projections_agree (b w : K) (hz : z ≠ 0) :
    cubicTrace (gaussianPair z) + b = gaussianPair (z^3) + b ∧
    ((gaussianPair z)^2-1)*((z-z⁻¹)*(w/z^2)) = (1-((z^3)⁻¹)^2)*(z*w) := by
  refine ⟨by rw [cubicTrace_pair hz], ?_⟩
  unfold gaussianPair
  field_simp
  ring

open GridComparison GridComparison.P256

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- On P-256 the two nonzero roots of the companion are reciprocal.
Together with 0 they give all three distinct roots over the base field. -/
theorem p256_companion_splits :
    ∃ u v : F, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u*v = 1 ∧
      (u-v)^2 = (bR : F)^2-4 ∧
      ∀ X : F, companion (bR : F) X = 0 ↔ X = 0 ∨ X = u ∨ X = v := by
  obtain ⟨hm, hp⟩ := p256_critical_symbols
  have hm' : ¬ IsSquare ((bR : F) - 2) := by
    simpa only [Int.cast_sub, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
  have hp' : ¬ IsSquare ((bR : F) + 2) := by
    simpa only [Int.cast_add, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
  obtain ⟨a, ha, hb, _⟩ := trace_negative_pair (by decide +kernel) hm' hp'
  unfold gaussianPair at hb
  have hd : (-a - -a⁻¹)^2 = (bR : F)^2-4 := by
    rw [← hb]
    field_simp
    ring
  refine ⟨-a, -a⁻¹, neg_ne_zero.mpr ha, neg_ne_zero.mpr (inv_ne_zero ha), ?_,
    by rw [neg_mul_neg, mul_inv_cancel₀ ha], hd, ?_⟩
  · intro he
    have hn : (bR : F)^2-4 ≠ 0 := by decide +kernel
    apply hn
    rw [← hd, he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · intro X
    have hf : companion (bR : F) X = X*((X - -a)*(X - -a⁻¹)) := by
      rw [companion, ← hb]
      field_simp
      ring
    rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end CompactDualSpectrum.ReciprocalCover

#print axioms CompactDualSpectrum.ReciprocalCover.rotated_projection
#print axioms CompactDualSpectrum.ReciprocalCover.companion_projection
#print axioms CompactDualSpectrum.ReciprocalCover.rotation_on_cover
#print axioms CompactDualSpectrum.ReciprocalCover.joint_projection
#print axioms CompactDualSpectrum.ReciprocalCover.joint_to_dual
#print axioms CompactDualSpectrum.ReciprocalCover.companion_to_dual
#print axioms CompactDualSpectrum.ReciprocalCover.projections_agree
#print axioms CompactDualSpectrum.ReciprocalCover.p256_companion_splits
