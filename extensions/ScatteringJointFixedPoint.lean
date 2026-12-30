import ReflectedRootBounds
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

open scoped Topology
open Filter

/-- In the open strip the scattering value factors as the reciprocal of ordinary
zeta times an explicit nonvanishing factor. This uses the reflected numerator
in the exterior half-plane and also holds for Lean's totalized values. -/
theorem scattering_half_eq_weight_mul_zeta_inv (w : ℂ) (hlo : 0 < w.re) (hhi : w.re < 1) :
    let weight := completedRiemannZeta (2 - w) / Complex.Gammaℝ w
    weight ≠ 0 ∧ SelbergZeta.modularScattering (w / 2) = weight * (riemannZeta w)⁻¹ := by
  dsimp only
  have hext : 1 < (2 - w).re := by simp [Complex.sub_re]; linarith
  have hγ := Complex.Gammaℝ_ne_zero_of_re_pos hlo
  have hw : w ≠ 0 := by rintro rfl; simp at hlo
  refine ⟨div_ne_zero (SelbergZeta.completedZeta_ne_zero_right_halfPlane hext) hγ, ?_⟩
  rw [SelbergZeta.modularScattering_eq_reflected_quotient, show 2 * (w / 2) = w by ring,
    riemannZeta_def_of_ne_zero hw, inv_div]
  exact (div_mul_div_cancel₀ hγ).symm

/-- A noncompact orbit forces a common obstruction at a zero or its reflection.
Every probe with two nonzero coordinates escapes there. Both analytic norms
diverge on the respective punctured neighborhoods. -/
theorem simultaneous_escape_of_noncompact_zeta_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) {t : ℝ} (ht : t ≠ 0)
    (hnc : ¬ IsCompact (closure (Set.range (mixedChartOrbit s t)))) :
    ∃ w : ℂ, (w = s ∨ w = 1 - s) ∧ 1 / 2 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0 ∧
      (∀ z : CompactChart, z.1 ≠ 0 → z.2 ≠ 0 →
        Tendsto (fun n : ℕ ↦ chartRadius ((arithmeticChartAction w t)^[n] z)) atTop atTop) ∧
      Tendsto (fun v : ℂ ↦ ‖(riemannZeta v)⁻¹‖) (𝓝[≠] w) atTop ∧
      Tendsto (fun p : ℂ ↦ ‖SelbergZeta.modularScattering p‖) (𝓝[≠] (w / 2)) atTop := by
  obtain ⟨w, hw, hlo, hhi, hzero⟩ := right_strip_zero_of_noncompact hz hnt ht hnc
  have hpos : 0 < w.re := by linarith
  have hp := (SelbergZeta.modularScattering_pole_half_iff w hpos hhi).mpr hzero
  have hi : meromorphicOrderAt riemannZeta⁻¹ w < 0 := by
    rwa [meromorphicOrderAt_inv, ← SelbergZeta.modularScattering_order_half_strip w hpos hhi]
  refine ⟨w, hw, hlo, hhi, hzero, ?_, tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg hi), tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg hp)⟩
  intro z hu hv
  have hm := lt_min (Complex.normSq_pos.mpr hu) (Complex.normSq_pos.mpr hv)
  have he := mixedChartOrbit_radius_tendsto_atTop w ht (ne_of_gt hlo)
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [he.eventually_ge_atTop (B / min (Complex.normSq z.1) (Complex.normSq z.2))] with n hn
  exact ((div_le_iff₀ hm).mp hn).trans (mixedChartOrbit_radius_le_probe w t n z)

/-- The bounded observable may change with the candidate zero. For an arithmetic
probe it suffices to return below a finite bound infinitely often. For either
meromorphic function bounded values arbitrarily near the candidate suffice. -/
theorem mixedChartOrbit_compact_of_alternative_bounds {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) {t : ℝ} (ht : t ≠ 0)
    (hb : ∀ w : ℂ, (w = s ∨ w = 1 - s) → 1 / 2 < w.re → w.re < 1 → riemannZeta w = 0 →
      (∃ (z : CompactChart) (B : ℝ), z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        ∃ᶠ n : ℕ in atTop, chartRadius ((arithmeticChartAction w t)^[n] z) ≤ B) ∨
      (∃ B : ℝ, ∃ᶠ v in 𝓝[≠] w, ‖(riemannZeta v)⁻¹‖ ≤ B) ∨
      (∃ B : ℝ, ∃ᶠ p in 𝓝[≠] (w / 2), ‖SelbergZeta.modularScattering p‖ ≤ B)) :
    IsCompact (closure (Set.range (mixedChartOrbit s t))) := by
  by_contra hnc
  obtain ⟨w, hw, hlo, hhi, hwz, hprobe, hζ, hφ⟩ :=
    simultaneous_escape_of_noncompact_zeta_zero hz hnt ht hnc
  have contradicts_escape {α : Type} {l : Filter α} {f : α → ℝ} {B : ℝ}
      (he : Tendsto f l atTop) (hbdd : ∃ᶠ x in l, f x ≤ B) : False := by
    exact hbdd (he.eventually_gt_atTop B |>.mono fun _ hx ↦ not_le.mpr hx)
  rcases hb w hw hlo hhi hwz with ⟨z, B, hu, hv, hbdd⟩ | ⟨B, hbdd⟩ | ⟨B, hbdd⟩
  · exact contradicts_escape (hprobe z hu hv) hbdd
  · exact contradicts_escape hζ hbdd
  · exact contradicts_escape hφ hbdd

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kernel_response_iterate_return_iff
#print axioms CompactDualSpectrum.zeta_zero_joint_return_iff_quarter_line_pole
#print axioms CompactDualSpectrum.modularScattering_pole_lifts_to_unique_zeta_root
#print axioms CompactDualSpectrum.riemannHypothesis_iff_modularScattering_pole_joint_return
#print axioms CompactDualSpectrum.riemannHypothesis_iff_modularScattering_pole_orbit_bounded
#print axioms CompactDualSpectrum.scattering_half_eq_weight_mul_zeta_inv
#print axioms CompactDualSpectrum.simultaneous_escape_of_noncompact_zeta_zero
#print axioms CompactDualSpectrum.mixedChartOrbit_compact_of_alternative_bounds
