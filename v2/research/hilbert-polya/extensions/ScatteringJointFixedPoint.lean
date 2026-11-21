import TwoSidedClosure
import JointOrbitBoundedness
import SelbergZeta.ModularScatteringResonances

/-!
# Modular scattering poles and joint finite return

For the explicit modular scattering coefficient, the spectral parameter at a
pole is half the corresponding zeta zero. The compact-dual action uses the
unscaled parameter. These theorems keep the change of parameter explicit.
-/

namespace CompactDualSpectrum

/-- For any parameter and any nonzero response, the kernel and response both
return after a positive number of iterations exactly on the critical line. -/
theorem kernel_response_iterate_return_iff (z : ℂ) {F : PowerSeries ℂ} (hF : F ≠ 0)
    {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ((arithmeticCoordinatePullback 1 z t)^[n] (signedKernel 1) = signedKernel 1 ∧
      (twoSidedStep z t)^[n] F = F) ↔ z.re = 1 / 2 := by
  rw [arithmeticCoordinatePullback_recursive_return_iff z ht hn,
    twoSidedStep_loop_iff z ht hF hn, and_self]

/-- On the zeta factor of the Gaussian root set, joint return corresponds to
a pole of the modular coefficient on the quarter line. The zeta-factor
condition distinguishes those roots from zeros contributed by the beta factor. -/
theorem zeta_zero_joint_return_iff_quarter_line_pole (r : ArithmeticRoot)
    {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (riemannZeta r.val = 0 ∧
      (jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
        (signedKernel 1, arithmeticKernelReadout (rootVector r))) ↔
      meromorphicOrderAt SelbergZeta.modularScattering (r.val / 2) < 0 ∧
        (r.val / 2).re = 1 / 4 := by
  rw [jointScaleStep_loop_iff r ht hn,
    SelbergZeta.modularScattering_pole_half_iff r.val r.property.1.1 r.property.1.2,
    Complex.div_ofNat_re]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> linarith

/-- Each modular pole in the half-strip lifts to the unique arithmetic root
above it, and the lifted parameter is a zero of the Riemann zeta factor. -/
theorem modularScattering_pole_lifts_to_unique_zeta_root (s : ℂ)
    (hlo : 0 < s.re) (hhi : s.re < 1 / 2)
    (hpole : meromorphicOrderAt SelbergZeta.modularScattering s < 0) :
    ∃! r : ArithmeticRoot, r.val = 2 * s ∧ riemannZeta r.val = 0 := by
  have hre : (2 * s).re = 2 * s.re := by simp
  have hpos : 0 < (2 * s).re := by rw [hre]; linarith
  have hlt : (2 * s).re < 1 := by rw [hre]; linarith
  have hz := (SelbergZeta.modularScattering_pole_half_iff (2 * s) hpos hlt).mp
    (by simpa only [show 2 * s / 2 = s by ring] using hpole)
  have hnt : ¬ ∃ k : ℕ, 2 * s = -2 * (k + 1) := by
    rintro ⟨k, hk⟩
    rw [hk] at hpos
    norm_num [Complex.mul_re] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨⟨2 * s, arithmetic_coverage hz hnt⟩, ⟨rfl, hz⟩,
    fun _ h ↦ Subtype.ext h.1⟩

/-- For any fixed nonzero logarithmic scale and positive iterate count, RH is
equivalent to joint return of the lifted root at every modular scattering
pole in the open half-strip. -/
theorem riemannHypothesis_iff_modularScattering_pole_joint_return
    {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      meromorphicOrderAt SelbergZeta.modularScattering s < 0 →
      ∃ r : ArithmeticRoot, r.val = 2 * s ∧
        (jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
          (signedKernel 1, arithmeticKernelReadout (rootVector r)) := by
  rw [SelbergZeta.riemannHypothesis_iff_modularScattering_poles_on_quarter_line]
  constructor
  · intro h s hlo hhi hpole
    obtain ⟨r, ⟨hr, _⟩, _⟩ := modularScattering_pole_lifts_to_unique_zeta_root s hlo hhi hpole
    refine ⟨r, hr, (jointScaleStep_loop_iff r ht hn).mpr ?_⟩
    rw [hr, show (2 * s).re = 2 * s.re by simp, h s hlo hhi hpole]
    norm_num
  · intro h s hlo hhi hpole
    obtain ⟨r, hr, hfix⟩ := h s hlo hhi hpole
    have hline := (jointScaleStep_loop_iff r ht hn).mp hfix
    rw [hr, show (2 * s).re = 2 * s.re by simp] at hline
    linarith

/-- RH is equivalent to bounding both forward-orbit observables at the root
above every pole. Each bound may depend on the pole and the chosen scale,
and must hold for the entire sequence of iterations. -/
theorem riemannHypothesis_iff_modularScattering_pole_orbit_bounded
    {t : ℝ} (ht : t ≠ 0) :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      meromorphicOrderAt SelbergZeta.modularScattering s < 0 →
      ∃ r : ArithmeticRoot, r.val = 2 * s ∧
        (∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B) ∧
        (∃ C : ℝ, ∀ n, jointKernelDiagonal r t n ≤ C) := by
  rw [riemannHypothesis_iff_modularScattering_pole_joint_return ht (n := 1) one_ne_zero]
  constructor
  · intro h s hlo hhi hpole
    obtain ⟨r, hr, hfix⟩ := h s hlo hhi hpole
    exact ⟨r, hr, (jointOrbit_bounded_iff_return r ht (k := 1) one_ne_zero).mpr hfix⟩
  · intro h s hlo hhi hpole
    obtain ⟨r, hr, hbounds⟩ := h s hlo hhi hpole
    exact ⟨r, hr, (jointOrbit_bounded_iff_return r ht (k := 1) one_ne_zero).mp hbounds⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kernel_response_iterate_return_iff
#print axioms CompactDualSpectrum.zeta_zero_joint_return_iff_quarter_line_pole
#print axioms CompactDualSpectrum.modularScattering_pole_lifts_to_unique_zeta_root
#print axioms CompactDualSpectrum.riemannHypothesis_iff_modularScattering_pole_joint_return
#print axioms CompactDualSpectrum.riemannHypothesis_iff_modularScattering_pole_orbit_bounded
