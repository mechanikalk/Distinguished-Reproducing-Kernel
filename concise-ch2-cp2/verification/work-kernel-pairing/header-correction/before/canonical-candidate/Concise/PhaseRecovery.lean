import Concise.NoncompactPairing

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

/-- Both actual kernel responses, restricted to their common physical ball.
No Hermitian symmetry is assumed of the candidate sesquilinear form. -/
def BallKernelCompatible (compact : Bool) (B : HermitianForm Homogeneous) : Prop :=
  ∀ u : HyperbolicTopology.Ball,
    (if compact then (B (affineLift u.val) (affineLift u.val))^3
     else ((B (affineLift u.val) (affineLift u.val))^3)⁻¹) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 u.val u.val

theorem kernel_diagonal_cubes (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (u : HyperbolicTopology.Ball) :
    (B (affineLift u.val) (affineLift u.val))^3 =
      (signedForm compact (affineLift u.val) (affineLift u.val))^3 := by
  cases compact with
  | false =>
    apply inv_injective
    have hu := h u
    change ((B (affineLift u.val) (affineLift u.val))^3)⁻¹ = _ at hu
    rw [hu, signedForm_apply, affine_pairing]
    simp [Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]
  | true =>
    have hu := h u
    rw [signedForm_apply, affine_pairing]
    simpa [Drk.FPL.KernelJetCarrier.kernel, signedDenominator] using hu

theorem signed_anchor (compact : Bool) : signedForm compact anchor anchor = 1 := by
  cases compact <;> simp [signedForm_apply, signedHermitian, anchor]

theorem kernel_anchor_cube (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) : (B anchor anchor)^3 = 1 := by
  have hzero := kernel_diagonal_cubes compact B h ⟨0, by simp⟩
  have he : affineLift (0 : Affine) = anchor := by
    ext i; fin_cases i <;> simp [affineLift, anchor]
  simpa only [he, signed_anchor, one_pow] using hzero

theorem kernel_anchor_nonzero (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) : B anchor anchor ≠ 0 := by
  intro hz
  have hc := kernel_anchor_cube compact B h
  rw [hz] at hc
  norm_num at hc

/-- Compatible sesquilinear forms differ by exactly the measured cube-root
scalar. This classification does not assume Hermitian symmetry. -/
theorem kernel_pairing_phase (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) : B = (B anchor anchor) • signedForm compact := by
  apply form_eq_of_anchor_ball_cubes
  · simp only [LinearMap.smul_apply, smul_eq_mul, signed_anchor, mul_one]
  · simpa only [LinearMap.smul_apply, smul_eq_mul, signed_anchor, mul_one] using
      kernel_anchor_nonzero compact B h
  · intro u
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow,
      kernel_anchor_cube compact B h, one_mul]
    exact kernel_diagonal_cubes compact B h u

/-- Every cube-root scalar is genuinely compatible; the phase is not
silently removed from the class of arbitrary sesquilinear forms. -/
theorem kernel_compatible_of_phase (compact : Bool) (c : ℂ) (hc : c^3 = 1) :
    BallKernelCompatible compact (c • signedForm compact) := by
  intro u
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow, hc, one_mul]
  cases compact <;> simp [signedForm_apply, affine_pairing,
    Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]

theorem kernel_pairing_classification (compact : Bool) (B : HermitianForm Homogeneous) :
    BallKernelCompatible compact B ↔ ∃ c : ℂ, c^3 = 1 ∧ B = c • signedForm compact := by
  constructor
  · intro h
    exact ⟨B anchor anchor, kernel_anchor_cube compact B h, kernel_pairing_phase compact B h⟩
  · rintro ⟨c, hc, rfl⟩
    exact kernel_compatible_of_phase compact c hc

theorem kernel_pairing_normalized (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) : (B anchor anchor)⁻¹ • B = signedForm compact := by
  calc
    (B anchor anchor)⁻¹ • B =
        (B anchor anchor)⁻¹ • ((B anchor anchor) • signedForm compact) :=
      congrArg (fun F : HermitianForm Homogeneous => (B anchor anchor)⁻¹ • F)
        (kernel_pairing_phase compact B h)
    _ = signedForm compact := by
      rw [smul_smul, inv_mul_cancel₀ (kernel_anchor_nonzero compact B h), one_smul]

/-- Hermitian symmetry follows for the normalized form; it is not imposed on B. -/
theorem kernel_normalized_hermitian (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (x y : Homogeneous) :
    ((B anchor anchor)⁻¹ • B) y x = star (((B anchor anchor)⁻¹ • B) x y) := by
  rw [kernel_pairing_normalized compact B h]
  exact signedForm_hermitian compact x y

/-- Multiplying a form by a nonzero scalar preserves its actual projector. -/
theorem projector_scalar (B : HermitianForm Homogeneous) (c : ℂ) (hc : c ≠ 0)
    (p : Homogeneous) : projector (c • B) p = projector B p := by
  apply LinearMap.ext
  intro x
  rw [projector_action, projector_action]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

theorem kernel_projector (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (p : Homogeneous) :
    projector B p = projector (signedForm compact) p := by
  calc
    projector B p = projector ((B anchor anchor) • signedForm compact) p :=
      congrArg (fun F : HermitianForm Homogeneous => projector F p)
        (kernel_pairing_phase compact B h)
    _ = projector (signedForm compact) p :=
      projector_scalar _ _ (kernel_anchor_nonzero compact B h) _

theorem kernel_form_ratio (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (x y z w : Homogeneous) :
    B x y / B z w = signedForm compact x y / signedForm compact z w := by
  calc
    B x y / B z w = ((B anchor anchor) • signedForm compact) x y /
        ((B anchor anchor) • signedForm compact) z w :=
      congrArg (fun F : HermitianForm Homogeneous => F x y / F z w)
        (kernel_pairing_phase compact B h)
    _ = signedForm compact x y / signedForm compact z w := by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      exact mul_div_mul_left _ _ (kernel_anchor_nonzero compact B h)

theorem kernel_zero_iff (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (x y : Homogeneous) :
    B x y = 0 ↔ signedForm compact x y = 0 := by
  have hv := congrArg (fun F : HermitianForm Homogeneous => F x y)
    (kernel_pairing_phase compact B h)
  change B x y = ((B anchor anchor) • signedForm compact) x y at hv
  rw [hv]
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
    kernel_anchor_nonzero compact B h, false_or]

/-- Projection uniqueness is invariant under the allowed scalar phase and
retains the explicit nonnull pole; no Hermitian premise on B is needed. -/
theorem kernel_projection_exists_unique (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (x p : Homogeneous) (hp : B p p ≠ 0) :
    ∃! y : Homogeneous, B y p = 0 ∧ ∃ a : ℂ, x-y = a • p := by
  have hs : signedHermitian compact p p ≠ 0 := by
    simpa only [signedForm_apply] using
      (not_congr (kernel_zero_iff compact B h p p)).mp hp
  apply (existsUnique_congr (fun y => ?_)).mpr
    (QuadranceSpread.projection_exists_unique compact x p hs)
  rw [kernel_zero_iff compact B h y p, signedForm_apply]

/-- The exact retained/discarded norm readouts are independent of the phase.
Geometric normalization still uses its original nonnull domains. -/
theorem kernel_quadrance_spread (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (x p : Homogeneous) :
    B (x-projector B p x) (x-projector B p x) / B x x =
        QuadranceSpread.quadrance compact x p ∧
      B (projector B p x) (projector B p x) / B x x =
        QuadranceSpread.pointLineSpread compact x p := by
  rw [kernel_projector compact B h p]
  simp only [kernel_form_ratio compact B h, projector_action, signedForm_apply,
    QuadranceSpread.quadrance, QuadranceSpread.pointLineSpread,
    QuadranceSpread.projected, QuadranceSpread.discarded_eq, and_self]

end Concise.PhaseRecovery
