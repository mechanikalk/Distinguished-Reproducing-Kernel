import Concise.PairingRecovery
import Concise.HyperbolicTopology

/-! Recover the noncompact pairing from its actual open-ball kernel data.
The complex field, vector space, affine chart and cubic exponent remain given.
No kernel equality outside the physical ball is assumed. -/
noncomputable section
namespace Concise.NoncompactPairing
open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors

def anchor : Homogeneous := ![1, 0, 0]
def tail (u : Affine) : Homogeneous := ![0, u 0, u 1]

theorem affine_diagonal_expand (B : HermitianForm Homogeneous) (u : Affine) (t : ℝ) :
    B (affineLift (t • u)) (affineLift (t • u)) =
      B anchor anchor + (t : ℂ) * (B (tail u) anchor + B anchor (tail u)) +
        (t : ℂ) ^ 2 * B (tail u) (tail u) := by
  have htstar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have he : affineLift (t • u) = anchor + (t : ℂ) • tail u := by
    ext i; fin_cases i <;> simp [affineLift, anchor, tail, Complex.real_smul]
  rw [he]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, starRingEnd_apply, htstar, smul_eq_mul]
  ring

/-- Every affine direction has two nonzero opposite real rescalings in the ball. -/
theorem opposite_scales_in_ball (u : Affine) :
    ∃ t : ℝ, t ≠ 0 ∧
      Complex.normSq ((t • u) 0) + Complex.normSq ((t • u) 1) < 1 ∧
      Complex.normSq (((-t) • u) 0) + Complex.normSq (((-t) • u) 1) < 1 := by
  let e := Complex.normSq (u 0) + Complex.normSq (u 1)
  have he : 0 ≤ e := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hd : 0 < e + 1 := by positivity
  let t : ℝ := (e + 1)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (ne_of_gt hd)
  have hs : t ^ 2 * e < 1 := by
    dsimp [t]
    rw [inv_pow, ← div_eq_inv_mul, div_lt_one (sq_pos_of_pos hd)]
    nlinarith [sq_nonneg e]
  refine ⟨t, ht, ?_, ?_⟩
  · simpa [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← mul_add, e, sq] using hs
  · simpa [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← mul_add, e, sq] using hs

/-- Agreement on the physical open ball determines the entire homogeneous
form by quadratic interpolation along each affine direction. -/
theorem form_eq_of_ball_diagonal (B C : HermitianForm Homogeneous)
    (h : ∀ u : HyperbolicTopology.Ball,
      B (affineLift u.val) (affineLift u.val) =
        C (affineLift u.val) (affineLift u.val)) : B = C := by
  apply PairingRecovery.form_eq_of_affine_diagonal
  intro u
  obtain ⟨t, ht, hp, hn⟩ := opposite_scales_in_ball u
  have hzero := h ⟨0, by simp⟩
  have hplus := h ⟨t • u, hp⟩
  have hminus := h ⟨(-t) • u, hn⟩
  change B (affineLift 0) (affineLift 0) = C (affineLift 0) (affineLift 0) at hzero
  have ha : B anchor anchor = C anchor anchor := by
    simpa [affineLift, anchor] using hzero
  change B (affineLift (t • u)) (affineLift (t • u)) =
    C (affineLift (t • u)) (affineLift (t • u)) at hplus
  change B (affineLift ((-t) • u)) (affineLift ((-t) • u)) =
    C (affineLift ((-t) • u)) (affineLift ((-t) • u)) at hminus
  rw [affine_diagonal_expand, affine_diagonal_expand, ha] at hplus hminus
  simp only [Complex.ofReal_neg, neg_sq] at hminus
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hv : B (tail u) (tail u) = C (tail u) (tail u) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 htC)
    linear_combination (hplus + hminus) / 2
  have hm : B (tail u) anchor + B anchor (tail u) =
      C (tail u) anchor + C anchor (tail u) := by
    apply mul_left_cancel₀ htC
    linear_combination hplus - (t : ℂ) ^ 2 * hv
  have he := affine_diagonal_expand B u 1
  have hf := affine_diagonal_expand C u 1
  rw [ha, hv, hm] at he
  simpa only [one_smul] using he.trans hf.symm

theorem noncompact_kernel_pairing_unique
    (B : HermitianForm Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HyperbolicTopology.Ball,
      ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹ =
        Drk.FPL.KernelJetCarrier.kernel false 3 u.val u.val) :
    B = signedForm false := by
  apply form_eq_of_ball_diagonal
  intro u
  apply PairingRecovery.real_cube_injective (hB _ _).symm
    (signedForm_hermitian false _ _).symm
  apply inv_injective
  rw [h, signedForm_apply, affine_pairing]
  simp [Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]

theorem noncompact_kernel_pairing_exists_unique :
    ∃! B : HermitianForm Homogeneous,
      (∀ x y, B y x = star (B x y)) ∧
      ∀ u : HyperbolicTopology.Ball,
        ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹ =
          Drk.FPL.KernelJetCarrier.kernel false 3 u.val u.val := by
  refine ⟨signedForm false, ⟨signedForm_hermitian false, ?_⟩, ?_⟩
  · intro u
    rw [signedForm_apply, affine_pairing]
    simp [Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]
  · intro B hB
    exact noncompact_kernel_pairing_unique B hB.1 hB.2

theorem noncompact_kernel_projection_exists_unique
    (B : HermitianForm Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HyperbolicTopology.Ball,
      ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹ =
        Drk.FPL.KernelJetCarrier.kernel false 3 u.val u.val)
    (x p : Homogeneous) (hp : B p p ≠ 0) :
    ∃! y : Homogeneous, B y p = 0 ∧ ∃ a : ℂ, x - y = a • p := by
  rw [noncompact_kernel_pairing_unique B hB h] at hp ⊢
  simp only [signedForm_apply] at hp ⊢
  exact QuadranceSpread.projection_exists_unique false x p hp

/-- Exact readout identification; normalization and geometric meaning retain
their original non-null domains. -/
theorem noncompact_kernel_quadrance_spread
    (B : HermitianForm Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HyperbolicTopology.Ball,
      ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹ =
        Drk.FPL.KernelJetCarrier.kernel false 3 u.val u.val)
    (x p : Homogeneous) :
    B (x - projector B p x) (x - projector B p x) / B x x =
        QuadranceSpread.quadrance false x p ∧
      B (projector B p x) (projector B p x) / B x x =
        QuadranceSpread.pointLineSpread false x p := by
  rw [noncompact_kernel_pairing_unique B hB h]
  simp only [projector_action, signedForm_apply, QuadranceSpread.quadrance,
    QuadranceSpread.pointLineSpread, QuadranceSpread.projected,
    QuadranceSpread.discarded_eq, and_self]

end Concise.NoncompactPairing
