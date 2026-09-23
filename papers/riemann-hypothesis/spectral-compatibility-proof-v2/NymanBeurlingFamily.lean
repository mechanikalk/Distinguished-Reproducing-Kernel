import FractionalPartMellin

/-! The Nyman–Beurling family on the unit scale interval and its Mellin
transforms.

For `0 < θ < 1` the function `ρ_θ(x) = {θ/x} - θ{1/x}` on `(0,1)` has Mellin
transform `-(θ^s - θ) ζ(s)/s` for `0 < Re s < 1`. It is built here from three
bounded pieces, each supported in `(0,1)`: the scaled tail `1_{x<θ}{θ/x}`,
the bridge `1_{θ<x<1} θ/x`, and `θ · 1_{x<1}{1/x}`. The scaled and unscaled
tails are Mellin transforms of the fractional-part tail after inversion and
dilation, so their values follow from `fractTailIntegral_eq_of_re_pos`.

Consequently every Mellin transform of the family vanishes at every zeta zero
in the strip, which is the `MellinVanishing` input of `ScaleOrbitClosure`.
The endpoint `riemannHypothesis_of_nymanBeurling_dense` then consumes exact
closure (density) of the family's span. The converse, that RH implies this
density, is Beurling's theorem and is not claimed here. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology Asymptotics
open scoped Interval

/-- `1_{(0,1)}(x) {1/x}` for `x > 0`. -/
def fractInv (x : ℝ) : ℂ := fractTail x⁻¹

theorem fractInv_measurable : Measurable fractInv := fractTail_measurable.comp measurable_inv

theorem fractInv_norm_le (x : ℝ) : ‖fractInv x‖ ≤ 1 := fractTail_norm_le _

theorem fractInv_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : fractInv x = 0 := by
  unfold fractInv fractTail
  rw [if_neg]
  exact not_lt.mpr (inv_le_one_of_one_le₀ hx)

/-- Bounded measurable functions vanishing beyond `1` have convergent Mellin
transforms on the right half-plane. -/
theorem mellinConvergent_of_bounded_of_vanish {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hvan : ∀ x, 1 ≤ x → f x = 0) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f s := by
  have hloc : LocallyIntegrableOn f (Ioi 0) := by
    refine (locallyIntegrable_iff.mpr fun k hk => ?_).locallyIntegrableOn _
    exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne hf.aestronglyMeasurable
      (Eventually.of_forall hC)
  have htop : f =O[atTop] fun t : ℝ => t ^ (-(s.re + 1)) := by
    refine IsBigO.of_bound 0 (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    rw [hvan t ht, norm_zero, zero_mul]
  have hbot : f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hC t
  exact mellinConvergent_of_isBigO_rpow hloc htop (by linarith) hbot hs

theorem mellin_add_sub_mul {f₁ f₂ f₃ : ℝ → ℂ} {s : ℂ} (c : ℂ)
    (h₁ : MellinConvergent f₁ s) (h₂ : MellinConvergent f₂ s) (h₃ : MellinConvergent f₃ s) :
    mellin (fun t => f₁ t + f₂ t - c * f₃ t) s =
      mellin f₁ s + mellin f₂ s - c * mellin f₃ s := by
  unfold mellin
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f₁ t + f₂ t - c * f₃ t)) =
      fun t : ℝ => ((t : ℂ) ^ (s - 1) • f₁ t + (t : ℂ) ^ (s - 1) • f₂ t) -
        c • ((t : ℂ) ^ (s - 1) • f₃ t) := by
    funext t
    simp only [smul_eq_mul]
    ring
  have hi₁₂ : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • f₁ t + (t : ℂ) ^ (s - 1) • f₂ t)
      (volume.restrict (Ioi 0)) := h₁.add h₂
  have hi₃ : Integrable (fun t : ℝ => c • ((t : ℂ) ^ (s - 1) • f₃ t))
      (volume.restrict (Ioi 0)) := h₃.smul c
  rw [hfun, integral_sub hi₁₂ hi₃, integral_add h₁ h₂, integral_smul, smul_eq_mul]

/-- The scaled tail `1_{x<θ}{θ/x}`. -/
def nbScaled (θ : ℝ) (x : ℝ) : ℂ := fractInv (θ⁻¹ * x)

/-- The bridge `1_{θ<x<1} θ/x`. -/
def nbBridge (θ : ℝ) (x : ℝ) : ℂ :=
  (Ioo θ 1).indicator (fun x : ℝ => (θ : ℂ) / (x : ℂ)) x

/-- The Nyman–Beurling function `{θ/x} - θ{1/x}` on `(0,1)`, extended by zero. -/
def nymanBeurling (θ : ℝ) (x : ℝ) : ℂ := nbScaled θ x + nbBridge θ x - (θ : ℂ) * fractInv x

variable {θ : ℝ}

theorem nymanBeurling_eq (hθ : θ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    nymanBeurling θ x =
      ((Int.fract (θ / x) : ℝ) : ℂ) - (θ : ℂ) * ((Int.fract x⁻¹ : ℝ) : ℂ) := by
  unfold nymanBeurling nbScaled nbBridge fractInv fractTail
  rw [indicator]
  have hx0 := hx.1
  have hθx : (θ⁻¹ * x)⁻¹ = θ / x := by rw [mul_inv, inv_inv, div_eq_mul_inv]
  rw [hθx, if_pos ((one_lt_inv₀ hx0).mpr hx.2)]
  by_cases h : x < θ
  · have h1 : 1 < θ / x := (one_lt_div hx0).mpr h
    rw [if_pos h1, if_neg fun hm => lt_asymm hm.1 h]
    ring
  · rw [not_lt] at h
    rw [if_neg (not_lt.mpr ((div_le_one hx0).mpr h))]
    rcases h.lt_or_eq with hlt | heq
    · rw [if_pos ⟨hlt, hx.2⟩,
        Int.fract_eq_self.mpr ⟨(div_pos hθ.1 hx0).le, (div_lt_one hx0).mpr hlt⟩]
      push_cast
      ring
    · rw [if_neg fun hm => ne_of_lt hm.1 heq, ← heq, div_self hθ.1.ne', Int.fract_one]
      simp

theorem nbScaled_measurable : Measurable (nbScaled θ) :=
  fractInv_measurable.comp (measurable_const.mul measurable_id)

theorem nbScaled_norm_le (x : ℝ) : ‖nbScaled θ x‖ ≤ 1 := fractInv_norm_le _

theorem nbScaled_eq_zero (hθ : θ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) : nbScaled θ x = 0 :=
  fractInv_eq_zero_of_one_le
    (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hθ.1).mpr hθ.2.le) hx)

theorem nbBridge_measurable : Measurable (nbBridge θ) :=
  (measurable_const.div Complex.measurable_ofReal).indicator measurableSet_Ioo

theorem nbBridge_norm_le (hθ : 0 < θ) (x : ℝ) : ‖nbBridge θ x‖ ≤ 1 := by
  unfold nbBridge
  rw [indicator]
  split_ifs with h
  · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hθ.le,
      Real.norm_of_nonneg (hθ.trans h.1).le]
    exact (div_le_one (hθ.trans h.1)).mpr h.1.le
  · simp

theorem nbBridge_eq_zero {x : ℝ} (hx : 1 ≤ x) : nbBridge θ x = 0 :=
  indicator_of_notMem (fun h => (not_lt.mpr hx) h.2) _

theorem nymanBeurling_measurable : Measurable (nymanBeurling θ) :=
  (nbScaled_measurable.add nbBridge_measurable).sub
    (measurable_const.mul fractInv_measurable)

theorem nymanBeurling_norm_le (hθ : θ ∈ Ioo (0 : ℝ) 1) (x : ℝ) : ‖nymanBeurling θ x‖ ≤ 3 := by
  have h1 := nbScaled_norm_le (θ := θ) x
  have h2 := nbBridge_norm_le hθ.1 x
  have h3 := fractInv_norm_le x
  have hθn : ‖(θ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
    exact hθ.2.le
  unfold nymanBeurling
  refine le_trans (norm_sub_le (nbScaled θ x + nbBridge θ x) ((θ : ℂ) * fractInv x)) ?_
  rw [norm_mul]
  refine le_trans (add_le_add (norm_add_le (nbScaled θ x) (nbBridge θ x)) le_rfl) ?_
  calc ‖nbScaled θ x‖ + ‖nbBridge θ x‖ + ‖(θ : ℂ)‖ * ‖fractInv x‖ ≤ 1 + 1 + 1 * 1 := by gcongr
    _ = 3 := by norm_num

theorem nymanBeurling_eq_zero (hθ : θ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    nymanBeurling θ x = 0 := by
  unfold nymanBeurling
  rw [nbScaled_eq_zero hθ hx, nbBridge_eq_zero hx, fractInv_eq_zero_of_one_le hx]
  simp

theorem nymanBeurling_memLp (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    MemLp (nymanBeurling θ) 2 unitScaleMeasure :=
  MemLp.of_bound nymanBeurling_measurable.aestronglyMeasurable 3
    (Eventually.of_forall (nymanBeurling_norm_le hθ))

/-- The Nyman–Beurling family as elements of the scale carrier. -/
def nymanBeurlingFamily (θ : Ioo (0 : ℝ) 1) : ScaleCarrier :=
  MemLp.toLp (nymanBeurling θ.1) (nymanBeurling_memLp θ.2)

theorem mellin_fractInv (s : ℂ) : mellin fractInv s = fractTailIntegral s :=
  mellin_comp_inv fractTail s

theorem mellin_nbScaled (hθ : 0 < θ) (s : ℂ) :
    mellin (nbScaled θ) s = (θ : ℂ) ^ s * fractTailIntegral s := by
  have h := mellin_comp_mul_left fractInv s (inv_pos.mpr hθ)
  change mellin (fun t => fractInv (θ⁻¹ * t)) s = _
  rw [h, mellin_fractInv, smul_eq_mul]
  congr 1
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hθ.le]
      exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]

theorem mellin_nbBridge (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs1 : s ≠ 1) :
    mellin (nbBridge θ) s = ((θ : ℂ) - (θ : ℂ) ^ s) / (s - 1) := by
  unfold mellin nbBridge
  have hsub : Ioo θ 1 ⊆ Ioi (0 : ℝ) := fun x hx => hθ.1.trans hx.1
  have h : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (Ioo θ 1).indicator (fun x : ℝ => (θ : ℂ) / (x : ℂ)) t =
      (Ioo θ 1).indicator (fun x : ℝ => (θ : ℂ) • (x : ℂ) ^ (s - 2)) t := by
    intro t
    by_cases ht : t ∈ Ioo θ 1
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (hθ.1.trans ht.1).ne'
      have h2 : (t : ℂ) ^ (s - 2) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-1 : ℂ) := by
        rw [← Complex.cpow_add _ _ ht0]
        congr 1
        ring
      rw [h2, Complex.cpow_neg_one, smul_eq_mul]
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  simp_rw [h]
  have hne : (s - 2 : ℂ) ≠ -1 := fun h => hs1 (by linear_combination h)
  have hnot : (0 : ℝ) ∉ [[θ, 1]] := by
    rw [uIcc_of_le hθ.2.le]
    exact fun h => (not_le.mpr hθ.1) h.1
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.1.ne'
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, integral_smul, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hθ.2.le, integral_cpow (Or.inr ⟨hne, hnot⟩),
    Complex.ofReal_one, Complex.one_cpow, show (s - 2 + 1 : ℂ) = s - 1 by ring,
    Complex.cpow_sub _ _ hθc, Complex.cpow_one]
  field_simp

/-- The Mellin transform of the Nyman–Beurling function in the strip. -/
theorem mellin_nymanBeurling (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (nymanBeurling θ) s = -(((θ : ℂ) ^ s - θ) * riemannZeta s / s) := by
  have hc₁ : MellinConvergent (nbScaled θ) s :=
    mellinConvergent_of_bounded_of_vanish nbScaled_measurable nbScaled_norm_le
      (fun x hx => nbScaled_eq_zero hθ hx) hs
  have hc₂ : MellinConvergent (nbBridge θ) s :=
    mellinConvergent_of_bounded_of_vanish nbBridge_measurable (nbBridge_norm_le hθ.1)
      (fun x hx => nbBridge_eq_zero hx) hs
  have hc₃ : MellinConvergent fractInv s :=
    mellinConvergent_of_bounded_of_vanish fractInv_measurable fractInv_norm_le
      (fun x hx => fractInv_eq_zero_of_one_le hx) hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  change mellin (fun t => nbScaled θ t + nbBridge θ t - (θ : ℂ) * fractInv t) s = _
  rw [mellin_add_sub_mul (θ : ℂ) hc₁ hc₂ hc₃, mellin_nbScaled hθ.1, mellin_nbBridge hθ hs1,
    mellin_fractInv, fractTailIntegral_eq_of_re_pos hs hs1]
  field_simp
  ring

/-- Every Mellin transform of the family vanishes at every zeta zero in the
right half of the strip: the `MellinVanishing` input is discharged. -/
theorem nymanBeurlingFamily_mellinVanishing : MellinVanishing nymanBeurlingFamily := by
  intro ρ hz h1 h2 θ
  have hρ : 0 < ρ.re := by linarith
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h2; norm_num at h2
  have hae : (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * (nymanBeurlingFamily θ) x) =ᵐ[unitScaleMeasure]
      fun x => (x : ℂ) ^ (ρ - 1) * nymanBeurling θ.1 x := by
    filter_upwards [MemLp.coeFn_toLp (nymanBeurling_memLp θ.2)] with x hx
    unfold nymanBeurlingFamily
    rw [hx]
  have hzero : ∀ x ∈ Ioi (0 : ℝ) \ Ioo 0 1, (x : ℂ) ^ (ρ - 1) • nymanBeurling θ.1 x = 0 := by
    intro x hx
    rw [nymanBeurling_eq_zero θ.2 (not_lt.mp fun h => hx.2 ⟨hx.1, h⟩), smul_zero]
  have hmel : mellin (nymanBeurling θ.1) ρ =
      ∫ x, (x : ℂ) ^ (ρ - 1) * nymanBeurling θ.1 x ∂unitScaleMeasure := by
    unfold mellin
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      hzero]
    rfl
  rw [integral_congr_ae hae, ← hmel, mellin_nymanBeurling θ.2 hρ hρ1, hz]
  simp

/-- Exact closure of the Nyman–Beurling scale orbit forces the critical line.
The hypothesis is the classical density condition; its converse is Beurling's
theorem and is not claimed. -/
theorem riemannHypothesis_of_nymanBeurling_dense
    (hdense : (Submodule.span ℂ (Set.range nymanBeurlingFamily)).topologicalClosure = ⊤) :
    RiemannHypothesis :=
  riemannHypothesis_of_scale_orbit_dense nymanBeurlingFamily
    nymanBeurlingFamily_mellinVanishing hdense

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.nymanBeurling_eq
#print axioms CompactDualSpectrum.mellin_nymanBeurling
#print axioms CompactDualSpectrum.nymanBeurlingFamily_mellinVanishing
#print axioms CompactDualSpectrum.riemannHypothesis_of_nymanBeurling_dense
