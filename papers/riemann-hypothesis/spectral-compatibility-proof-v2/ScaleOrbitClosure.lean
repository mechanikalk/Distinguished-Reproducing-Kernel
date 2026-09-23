import SpectralCompatibility
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Measure

/-! The scale carrier and the exact-closure (density) form of the critical-line
condition.

The scale group acts unitarily on the log-scale carrier `L²(ℝ)`; its
characters `exp((ρ-1/2) y)` are unitary exactly on the critical line, but none
of them is normalizable, so the line cannot be reached through eigenvectors.
The normalizable object is instead the *off-line direction*
`x ↦ conj(x^(ρ-1))` on the unit interval: it is square-integrable exactly when
`Re ρ > 1/2`. If the Mellin transforms of a family of sections vanish at a
zeta zero with `Re ρ > 1/2`, that direction is a nonzero vector orthogonal to
the whole family, so the closed span of the family is a proper subspace.
Exact closure of the scale orbit (density) therefore forces every zero to
the line, using the functional equation for the reflected half of the strip.

What is proved here: everything except the Mellin-vanishing property of a
concrete family, which is isolated as `MellinVanishing`. For the classical
Nyman–Beurling family `ρ_θ(x) = {θ/x} - θ{1/x}` it is the identity
`∫₀¹ ρ_θ(x) x^{s-1} dx = -(θ^s - θ) ζ(s)/s` on `0 < Re s < 1`. The converse
(RH implies density) is Beurling's theorem and is not claimed. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set
open scoped InnerProductSpace

/-- Lebesgue measure on the unit scale interval. -/
noncomputable abbrev unitScaleMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- The unit-interval scale carrier `L²(0,1)`. -/
abbrev ScaleCarrier := Lp ℂ 2 unitScaleMeasure

/-- The log-scale carrier `L²(ℝ)`, on which dilations act as translations. -/
abbrev LogScaleCarrier := Lp ℂ 2 (volume : Measure ℝ)

/-- Scale transport by `exp t` in log coordinates. It is a linear isometry: the
scale group is unitary on the carrier before any root is mentioned. -/
noncomputable def logScaleShift (t : ℝ) : LogScaleCarrier →ₗᵢ[ℂ] LogScaleCarrier :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun y : ℝ => y + t) (measurePreserving_add_right volume t)

theorem logScaleShift_norm (t : ℝ) (f : LogScaleCarrier) : ‖logScaleShift t f‖ = ‖f‖ :=
  (logScaleShift t).norm_map f

/-- The candidate free direction of parameter `ρ` on the unit interval. -/
noncomputable def offLineDirection (ρ : ℂ) (x : ℝ) : ℂ :=
  (starRingEnd ℂ) ((x : ℂ) ^ (ρ - 1))

theorem offLineDirection_continuousOn (ρ : ℂ) :
    ContinuousOn (offLineDirection ρ) (Ioo 0 1) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact Complex.continuous_conj.continuousAt.comp
    (Complex.continuousAt_ofReal_cpow_const x (ρ - 1) (Or.inr hx.1.ne'))

theorem offLineDirection_aestronglyMeasurable (ρ : ℂ) :
    AEStronglyMeasurable (offLineDirection ρ) unitScaleMeasure :=
  (offLineDirection_continuousOn ρ).aestronglyMeasurable measurableSet_Ioo

theorem offLineDirection_norm_sq {ρ : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖offLineDirection ρ x‖ ^ 2 = x ^ (2 * ρ.re - 2) := by
  rw [offLineDirection, RCLike.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    ← Real.rpow_two, ← Real.rpow_mul hx.le]
  congr 1
  simp only [Complex.sub_re, Complex.one_re]
  ring

theorem offLineDirection_ne_zero {ρ : ℂ} {x : ℝ} (hx : 0 < x) : offLineDirection ρ x ≠ 0 := by
  intro h
  rw [offLineDirection, map_eq_zero, Complex.cpow_eq_zero_iff] at h
  exact hx.ne' (by exact_mod_cast h.1)

/-- Normalizability of the off-line direction is exactly the right half of the
strip. On the line and to its left it is not square-integrable. -/
theorem offLineDirection_memLp_iff (ρ : ℂ) :
    MemLp (offLineDirection ρ) 2 unitScaleMeasure ↔ 1 / 2 < ρ.re := by
  rw [memLp_two_iff_integrable_sq_norm (offLineDirection_aestronglyMeasurable ρ)]
  have hcongr : IntegrableOn (fun x : ℝ => ‖offLineDirection ρ x‖ ^ 2) (Ioo 0 1) ↔
      IntegrableOn (fun x : ℝ => x ^ (2 * ρ.re - 2)) (Ioo 0 1) :=
    integrableOn_congr_fun (fun x hx => offLineDirection_norm_sq hx.1) measurableSet_Ioo
  change IntegrableOn _ (Ioo 0 1) volume ↔ _
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
  constructor <;> intro h <;> linarith

/-- The off-line direction as an element of the carrier, for `Re ρ > 1/2`. -/
noncomputable def offLineVector (ρ : ℂ) (hρ : 1 / 2 < ρ.re) : ScaleCarrier :=
  MemLp.toLp (offLineDirection ρ) ((offLineDirection_memLp_iff ρ).mpr hρ)

theorem offLineVector_ne_zero (ρ : ℂ) (hρ : 1 / 2 < ρ.re) : offLineVector ρ hρ ≠ 0 := by
  intro h0
  have hae : offLineDirection ρ =ᵐ[unitScaleMeasure] 0 :=
    (MemLp.coeFn_toLp _).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0)
  have hae' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (0 : ℝ) 1 → offLineDirection ρ x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  have hnot : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioo (0 : ℝ) 1 :=
    hae'.mono fun x hx hmem => offLineDirection_ne_zero hmem.1 (hx hmem)
  have hzero : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr hnot
  rw [Real.volume_Ioo] at hzero
  norm_num at hzero

/-- Pairing with the off-line direction is the Mellin transform at `ρ`. -/
theorem inner_offLineVector (ρ : ℂ) (hρ : 1 / 2 < ρ.re) (f : ScaleCarrier) :
    ⟪offLineVector ρ hρ, f⟫_ℂ = ∫ x, (x : ℂ) ^ (ρ - 1) * f x ∂unitScaleMeasure := by
  unfold offLineVector
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp ((offLineDirection_memLp_iff ρ).mpr hρ)] with x hx
  rw [hx, RCLike.inner_apply', offLineDirection, Complex.conj_conj]

/-- A nonzero vector orthogonal to a family obstructs exact closure of its span. -/
theorem closure_span_ne_top_of_orthogonal {ι : Type*} (F : ι → ScaleCarrier)
    (g : ScaleCarrier) (hg : g ≠ 0) (horth : ∀ i, ⟪g, F i⟫_ℂ = 0) :
    (Submodule.span ℂ (Set.range F)).topologicalClosure ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℂ (Set.range F) ≤ (ℂ ∙ g)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth i)
  have hcl : (Submodule.span ℂ (Set.range F)).topologicalClosure ≤ (ℂ ∙ g)ᗮ :=
    Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
  rw [htop] at hcl
  have hg' : g ∈ (ℂ ∙ g)ᗮ := hcl Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hg'
  exact hg hg'

/-- The remaining analytic input, isolated: the Mellin transforms of the
family vanish at every zeta zero in the right half of the strip. -/
def MellinVanishing {ι : Type*} (F : ι → ScaleCarrier) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 → ∀ i,
    ∫ x, (x : ℂ) ^ (ρ - 1) * F i x ∂unitScaleMeasure = 0

/-- A zeta zero to the right of the line is a normalizable free direction of
the closed state: it obstructs exact closure of the family's span. -/
theorem offLine_zero_obstructs_density {ι : Type*} (F : ι → ScaleCarrier)
    (hF : MellinVanishing F) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) :
    (Submodule.span ℂ (Set.range F)).topologicalClosure ≠ ⊤ :=
  closure_span_ne_top_of_orthogonal F (offLineVector ρ h1) (offLineVector_ne_zero ρ h1)
    fun i => by rw [inner_offLineVector]; exact hF ρ hz h1 h2 i

/-- Exact closure of the scale orbit forces the critical line. The left half
of the strip is handled by the functional equation. -/
theorem riemannHypothesis_of_scale_orbit_dense {ι : Type*} (F : ι → ScaleCarrier)
    (hF : MellinVanishing F)
    (hdense : (Submodule.span ℂ (Set.range F)).topologicalClosure = ⊤) :
    RiemannHypothesis := by
  intro s hz hnontrivial _
  obtain ⟨h0, h1⟩ := nontrivial_zero_mem_strip hz hnontrivial
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsn : ∀ n : ℕ, s ≠ -n := by
      intro n h
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs1 : s ≠ 1 := by
      intro h
      rw [h] at h1
      norm_num at h1
    have hz' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_one_sub hsn hs1, hz, mul_zero]
    have hre : (1 - s).re = 1 - s.re := by simp
    exact offLine_zero_obstructs_density F hF hz' (by rw [hre]; linarith) (by rw [hre]; linarith)
      hdense
  · exact offLine_zero_obstructs_density F hF hz hgt h1 hdense

/-! ## The constant section

The constant function on the unit interval is the Mellin-side `1/s`. Membership
of the constant in the closed span is the Báez-Duarte form of exact closure; it
is weaker than density of the span and is the form appropriate to an integer
subfamily, whose dilation orbit need not reach every indicator. -/

/-- The constant section `1` on the unit scale interval. -/
def constantSection : ScaleCarrier := MemLp.toLp (fun _ : ℝ => (1 : ℂ)) (memLp_const 1)

theorem inner_offLineVector_constantSection (ρ : ℂ) (hρ : 1 / 2 < ρ.re) :
    ⟪offLineVector ρ hρ, constantSection⟫_ℂ = 1 / ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  rw [inner_offLineVector]
  have hae : (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * constantSection x) =ᵐ[unitScaleMeasure]
      fun x : ℝ => (x : ℂ) ^ (ρ - 1) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := unitScaleMeasure) (1 : ℂ))] with x hx
    unfold constantSection
    rw [hx, mul_one]
  rw [integral_congr_ae hae]
  change (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (ρ - 1)) = 1 / ρ
  have hre : -1 < (ρ - 1).re := by simp; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre), sub_add_cancel, Complex.ofReal_one, Complex.one_cpow,
    Complex.ofReal_zero, Complex.zero_cpow hρ0, sub_zero]

/-- A nonzero vector orthogonal to a family, but not to the constant, keeps the
constant out of the closed span. -/
theorem constantSection_notMem_closure_of_orthogonal {ι : Type*} (F : ι → ScaleCarrier)
    (g : ScaleCarrier) (horth : ∀ i, ⟪g, F i⟫_ℂ = 0) (hc : ⟪g, constantSection⟫_ℂ ≠ 0) :
    constantSection ∉ (Submodule.span ℂ (Set.range F)).topologicalClosure := by
  intro hmem
  have hle : Submodule.span ℂ (Set.range F) ≤ (ℂ ∙ g)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth i)
  have hcl : (Submodule.span ℂ (Set.range F)).topologicalClosure ≤ (ℂ ∙ g)ᗮ :=
    Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
  exact hc (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hcl hmem))

theorem offLine_zero_obstructs_constant {ι : Type*} (F : ι → ScaleCarrier)
    (hF : MellinVanishing F) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) :
    constantSection ∉ (Submodule.span ℂ (Set.range F)).topologicalClosure :=
  constantSection_notMem_closure_of_orthogonal F (offLineVector ρ h1)
    (fun i => by rw [inner_offLineVector]; exact hF ρ hz h1 h2 i)
    (by
      rw [inner_offLineVector_constantSection]
      exact one_div_ne_zero fun h => by rw [h] at h1; norm_num at h1)

/-- Báez-Duarte form: the constant in the closed span forces the critical line. -/
theorem riemannHypothesis_of_constantSection_mem_closure {ι : Type*} (F : ι → ScaleCarrier)
    (hF : MellinVanishing F)
    (hmem : constantSection ∈ (Submodule.span ℂ (Set.range F)).topologicalClosure) :
    RiemannHypothesis := by
  intro s hz hnontrivial _
  obtain ⟨h0, h1⟩ := nontrivial_zero_mem_strip hz hnontrivial
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsn : ∀ n : ℕ, s ≠ -n := by
      intro n h
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs1 : s ≠ 1 := by
      intro h
      rw [h] at h1
      norm_num at h1
    have hz' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_one_sub hsn hs1, hz, mul_zero]
    have hre : (1 - s).re = 1 - s.re := by simp
    exact offLine_zero_obstructs_constant F hF hz' (by rw [hre]; linarith) (by rw [hre]; linarith)
      hmem
  · exact offLine_zero_obstructs_constant F hF hz hgt h1 hmem

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.inner_offLineVector_constantSection
#print axioms CompactDualSpectrum.riemannHypothesis_of_constantSection_mem_closure
#print axioms CompactDualSpectrum.logScaleShift_norm
#print axioms CompactDualSpectrum.offLineDirection_memLp_iff
#print axioms CompactDualSpectrum.offLineVector_ne_zero
#print axioms CompactDualSpectrum.inner_offLineVector
#print axioms CompactDualSpectrum.closure_span_ne_top_of_orthogonal
#print axioms CompactDualSpectrum.offLine_zero_obstructs_density
#print axioms CompactDualSpectrum.riemannHypothesis_of_scale_orbit_dense
