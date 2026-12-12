import NoncompactPairing

/-! Private phase recovery. The physical-ball kernel determines an arbitrary
sesquilinear form up to an explicit cube-root scalar. Scalar and topological
foundations remain; this file is not part of the main concise development. -/
noncomputable section
namespace Concise.PhaseRecovery
open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors NoncompactPairing
open Filter
open scoped Topology

/-- A shared nonzero anchor selects the same local cubic branch. -/
theorem form_eq_of_anchor_ball_cubes
    (B C : HermitianForm Homogeneous)
    (ha : B anchor anchor = C anchor anchor) (hc : C anchor anchor ≠ 0)
    (h : ∀ u : HyperbolicTopology.Ball,
      (B (affineLift u.val) (affineLift u.val)) ^ 3 =
        (C (affineLift u.val) (affineLift u.val)) ^ 3) : B = C := by
  apply PairingRecovery.form_eq_of_affine_diagonal
  intro u
  let q : ℝ → ℂ := fun t => B anchor anchor +
    (t : ℂ) * (B (tail u) anchor + B anchor (tail u)) + (t : ℂ)^2 * B (tail u) (tail u)
  let r : ℝ → ℂ := fun t => C anchor anchor +
    (t : ℂ) * (C (tail u) anchor + C anchor (tail u)) + (t : ℂ)^2 * C (tail u) (tail u)
  have hfcont : Continuous (fun t : ℝ => (q t)^2 + q t * r t + (r t)^2) := by
    dsimp [q, r]
    fun_prop
  have hfzero : (q 0)^2 + q 0 * r 0 + (r 0)^2 ≠ 0 := by
    have he : (q 0)^2 + q 0 * r 0 + (r 0)^2 = 3 * (C anchor anchor)^2 := by
      simp only [q, r, Complex.ofReal_zero, zero_mul, add_zero, ha]
      ring
    rw [he]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)
  have hfnear := hfcont.continuousAt.eventually_ne hfzero
  have hbcont : Continuous (fun t : ℝ =>
      Complex.normSq ((t • u) 0) + Complex.normSq ((t • u) 1)) := by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
    fun_prop
  have hbnear : ∀ᶠ t : ℝ in 𝓝 0,
      Complex.normSq ((t • u) 0) + Complex.normSq ((t • u) 1) < 1 :=
    hbcont.continuousAt.eventually_lt continuousAt_const (by simp)
  have heq : ∀ᶠ t : ℝ in 𝓝 0, q t = r t := by
    filter_upwards [hfnear, hbnear] with t hft hbt
    have hcube := h ⟨t • u, hbt⟩
    change (B (affineLift (t • u)) (affineLift (t • u)))^3 =
      (C (affineLift (t • u)) (affineLift (t • u)))^3 at hcube
    rw [affine_diagonal_expand, affine_diagonal_expand] at hcube
    change (q t)^3 = (r t)^3 at hcube
    have hz : (q t-r t) * ((q t)^2 + q t*r t + (r t)^2) = 0 := by
      linear_combination hcube
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hft)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp heq
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htp : dist t 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith
  have htn : dist (-t) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg]
    simpa only [Real.dist_eq, sub_zero] using htp
  have hp := he htp
  have hn := he htn
  dsimp [q, r] at hp hn
  rw [ha] at hp hn
  simp only [Complex.ofReal_neg, neg_sq] at hn
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have hv : B (tail u) (tail u) = C (tail u) (tail u) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 htC)
    linear_combination (hp + hn) / 2
  have hm : B (tail u) anchor + B anchor (tail u) =
      C (tail u) anchor + C anchor (tail u) := by
    apply mul_left_cancel₀ htC
    linear_combination hp - (t : ℂ)^2 * hv
  have hB := affine_diagonal_expand B u 1
  have hC := affine_diagonal_expand C u 1
  rw [ha, hv, hm] at hB
  simpa only [one_smul] using hB.trans hC.symm

/-- The actual physical-ball inverse-cubic response, with no symmetry premise. -/
def BallKernelCompatible (B : HermitianForm Homogeneous) : Prop :=
  ∀ u : HyperbolicTopology.Ball,
    ((B (affineLift u.val) (affineLift u.val))^3)⁻¹ =
      Drk.FPL.KernelJetCarrier.kernel false 3 u.val u.val

theorem kernel_diagonal_cubes (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) (u : HyperbolicTopology.Ball) :
    (B (affineLift u.val) (affineLift u.val))^3 =
      (signedForm false (affineLift u.val) (affineLift u.val))^3 := by
  apply inv_injective
  rw [h, signedForm_apply, affine_pairing]
  simp [Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]

theorem signed_anchor : signedForm false anchor anchor = 1 := by
  simp [signedForm_apply, signedHermitian, anchor]

theorem kernel_anchor_cube (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) : (B anchor anchor)^3 = 1 := by
  have hzero := kernel_diagonal_cubes B h ⟨0, by simp⟩
  have he : affineLift (0 : Affine) = anchor := by
    ext i; fin_cases i <;> simp [affineLift, anchor]
  simpa only [he, signed_anchor, one_pow] using hzero

theorem kernel_anchor_nonzero (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) : B anchor anchor ≠ 0 := by
  intro hz
  have hc := kernel_anchor_cube B h
  rw [hz] at hc
  norm_num at hc

/-- Arbitrary compatible sesquilinear forms differ by exactly the measured
cube-root scalar. The original form need not be Hermitian. -/
theorem kernel_pairing_phase (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) : B = (B anchor anchor) • signedForm false := by
  apply form_eq_of_anchor_ball_cubes
  · simp only [LinearMap.smul_apply, smul_eq_mul, signed_anchor, mul_one]
  · simpa only [LinearMap.smul_apply, smul_eq_mul, signed_anchor, mul_one] using
      kernel_anchor_nonzero B h
  · intro u
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow,
      kernel_anchor_cube B h, one_mul]
    exact kernel_diagonal_cubes B h u

theorem kernel_pairing_normalized (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) : (B anchor anchor)⁻¹ • B = signedForm false := by
  conv_lhs => rw [kernel_pairing_phase B h]
  rw [smul_smul, inv_mul_cancel₀ (kernel_anchor_nonzero B h), one_smul]

/-- Hermitian symmetry follows for the normalized form; it is not imposed on B. -/
theorem kernel_normalized_hermitian (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible B) (x y : Homogeneous) :
    ((B anchor anchor)⁻¹ • B) y x = star (((B anchor anchor)⁻¹ • B) x y) := by
  rw [kernel_pairing_normalized B h]
  exact signedForm_hermitian false x y

end Concise.PhaseRecovery
