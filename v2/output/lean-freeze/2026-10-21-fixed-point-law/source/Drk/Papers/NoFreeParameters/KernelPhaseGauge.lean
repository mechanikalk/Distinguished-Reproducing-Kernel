import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout

/-!
The phase differential of a nonzero complex evaluation is Im(f'/f). Its
product rule separates a section's phase from a local multiplier's phase.
Thus exact scalar-kernel preservation pins this readout, while weighted
kernel transport requires a separate multiplier calculation. A real
multiplier adds no phase; a unit-modulus multiplier may add one even though
the modulus-squared (and hence a diagonal kernel weight) is unchanged.

These are regular-point identities, not logarithms of the singular CH
boundary diagonal. They do not identify any H/O candidate with the actual
complex section space.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelPhaseGauge

/-- A branch-independent logarithmic phase differential at a nonzero value. -/
-- Review role: SUPPORT | KernelPhaseGauge.phaseVelocity
def phaseVelocity (value velocity : ℂ) : ℝ := (velocity / value).im

/-- The phase contribution from a multiplier is additive. -/
-- Review role: MAIN | KernelPhaseGauge.phaseVelocity_product
theorem phaseVelocity_product (a b x y : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    phaseVelocity (a * b) (x * b + a * y) =
      phaseVelocity a x + phaseVelocity b y := by
  have he : (x * b + a * y) / (a * b) = x / a + y / b := by
    field_simp
  simp only [phaseVelocity, he, Complex.add_im]

/-- Apply the product calculation to differentiated evaluation curves. -/
-- Review role: BRIDGE | KernelPhaseGauge.phaseVelocity_of_product_curve
theorem phaseVelocity_of_product_curve {f g : ℝ → ℂ} {t : ℝ} {x y : ℂ}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t)
    (hf0 : f t ≠ 0) (hg0 : g t ≠ 0) :
    phaseVelocity (f t * g t) (deriv (fun u => f u * g u) t) =
      phaseVelocity (f t) x + phaseVelocity (g t) y := by
  change phaseVelocity (f t * g t) (deriv (f * g) t) = _
  rw [(hf.mul hg).deriv]
  exact phaseVelocity_product _ _ _ _ hf0 hg0

/-- Even a variable real multiplier has zero added phase differential. -/
-- Review role: MAIN | KernelPhaseGauge.phaseVelocity_real_multiplier
theorem phaseVelocity_real_multiplier (c d : ℝ) (a x : ℂ)
    (hc : c ≠ 0) (ha : a ≠ 0) :
    phaseVelocity ((c : ℂ) * a) ((d : ℂ) * a + (c : ℂ) * x) =
      phaseVelocity a x := by
  rw [phaseVelocity_product _ _ _ _ (Complex.ofReal_ne_zero.mpr hc) ha]
  simp [phaseVelocity, ← Complex.ofReal_div]

/-- A rotating unit multiplier contributes nonzero phase without any
change in modulus. This is an evaluation-gauge diagnostic, not a DRK rule. -/
-- Review role: DIAGNOSTIC | KernelPhaseGauge.unit_phase_multiplier
theorem unit_phase_multiplier :
    (∀ t : ℝ, Complex.normSq (Complex.exp ((t : ℂ) * Complex.I)) = 1) ∧
    phaseVelocity (1 : ℂ) Complex.I = 1 := by
  constructor
  · intro t
    rw [← Complex.sq_norm, Complex.norm_exp]
    simp
  · simp [phaseVelocity]

end Drk.FPL.KernelPhaseGauge
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
