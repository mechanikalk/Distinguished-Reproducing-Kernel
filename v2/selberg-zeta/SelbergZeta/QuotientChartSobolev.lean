import SelbergZeta.QuotientChartEnergy
import SelbergZeta.L2MeasureBound
import SelbergZeta.QuotientSmoothCore
import SelbergZeta.QuotientSobolevInjective

/-!
Bounded restriction of the completed quotient Sobolev space to arbitrary
compact covering-space charts. The map is constructed on smooth automorphic
functions and extended by the proved finite-overlap energy estimate. The
local weak derivative equations therefore hold even across identified sides.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff ENNReal InnerProductSpace

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

theorem withLp2_norm_le_add {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (u : WithLp 2 (A × B)) : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  have he : u = WithLp.toLp 2 (u.fst, (0 : B)) + WithLp.toLp 2 ((0 : A), u.snd) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp
  calc
    ‖u‖ = ‖WithLp.toLp 2 (u.fst, (0 : B)) + WithLp.toLp 2 ((0 : A), u.snd)‖ := congrArg norm he
    _ ≤ ‖WithLp.toLp 2 (u.fst, (0 : B))‖ + ‖WithLp.toLp 2 ((0 : A), u.snd)‖ := norm_add_le _ _
    _ = _ := by simp

theorem quotientEnergyJet_norm_le_sum {D : Set ℍ} (u : quotientEnergyJet (G := G) D) :
    ‖u‖ ≤ ‖u.fst‖ + ‖u.snd.fst‖ + ‖u.snd.snd‖ := by
  have h₁ := withLp2_norm_le_add u
  have h₂ := withLp2_norm_le_add u.snd
  linarith only [h₁, h₂]

theorem quotientEnergyJet_component_le {D : Set ℍ} (u : quotientEnergyJet (G := G) D) :
    ‖u.fst‖ ≤ ‖u‖ ∧ ‖u.snd.fst‖ ≤ ‖u‖ ∧ ‖u.snd.snd‖ ≤ ‖u‖ := by
  exact ⟨WithLp.norm_fst_le _ u, (WithLp.norm_fst_le _ u.snd).trans (WithLp.norm_snd_le _ u),
    (WithLp.norm_snd_le _ u.snd).trans (WithLp.norm_snd_le _ u)⟩

/-- A finite product estimate, kept separate from the quotient geometry. -/
theorem quotientEnergyJet_norm_bound {D K : Set ℍ}
    (u : quotientEnergyJet (G := G) D) (v : quotientEnergyJet (G := G) K)
    (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hv : ‖v.fst‖ ≤ a * ‖u.fst‖)
    (hx : ‖v.snd.fst‖ ≤ C * (‖u.snd.fst‖ + ‖u.snd.snd‖))
    (hy : ‖v.snd.snd‖ ≤ C * (‖u.snd.fst‖ + ‖u.snd.snd‖)) :
    ‖v‖ ≤ (a + 4 * C) * ‖u‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := quotientEnergyJet_component_le u
  calc
    ‖v‖ ≤ ‖v.fst‖ + ‖v.snd.fst‖ + ‖v.snd.snd‖ := quotientEnergyJet_norm_le_sum v
    _ ≤ a * ‖u.fst‖ +
        C * (‖u.snd.fst‖ + ‖u.snd.snd‖) + C * (‖u.snd.fst‖ + ‖u.snd.snd‖) :=
      add_le_add (add_le_add hv hx) hy
    _ ≤ a * ‖u‖ + C * (‖u‖ + ‖u‖) + C * (‖u‖ + ‖u‖) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hC))
        (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hC)
    _ = _ := by ring


variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

theorem quotientSmoothCore_le (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    quotientSmoothCore (G := Γ) D ≤ quotientSmoothCore (G := Γ) K := by
  intro q hq
  exact ⟨hq.1, hq.2.1.of_measure_le_smul (by simp)
    (compact_orbitMeasure_le hD hDc hK).choose_spec,
    quotientFrameDerivative_compact_memLp Γ hD hDc hK q hq.1 hq.2.2.1 hq.2.2.2 1,
    quotientFrameDerivative_compact_memLp Γ hD hDc hK q hq.1 hq.2.2.1 hq.2.2.2 Complex.I⟩

def quotientSmoothCoreRestrict :
    quotientSmoothCore (G := Γ) D →ₗ[ℂ] quotientSmoothCore (G := Γ) K :=
  Submodule.inclusion (quotientSmoothCore_le Γ hD hDc hK)

theorem quotientSmoothCoreRestrict_value (q : quotientSmoothCore (G := Γ) D) :
    (quotientSmoothCoreRestrict Γ hD hDc hK q).1 = q.1 :=
  Submodule.coe_inclusion (quotientSmoothCore_le Γ hD hDc hK) q

def quotientSmoothChartMap :
    quotientSmoothCore (G := Γ) D →ₗ[ℂ] quotientSobolev (G := Γ) K :=
  (quotientSmoothCoreInclusion (G := Γ) K).comp (quotientSmoothCoreRestrict Γ hD hDc hK)

theorem quotientSmoothChartMap_norm (q : quotientSmoothCore (G := Γ) D) :
    ‖quotientSmoothChartMap Γ hD hDc hK q‖ =
      ‖quotientSmoothCoreJet (G := Γ) K (quotientSmoothCoreRestrict Γ hD hDc hK q)‖ := rfl

omit [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] in
theorem quotientSmoothCoreInclusion_norm (q : quotientSmoothCore (G := Γ) D) :
    ‖quotientSmoothCoreInclusion (G := Γ) D q‖ = ‖quotientSmoothCoreJet (G := Γ) D q‖ := rfl

/-- Compare two smooth jets of the same function before constructing any
chart map. Abstracting the two core elements also keeps kernel reduction local. -/
theorem quotientSmoothCore_sameValue_norm_bound (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ (q : quotientSmoothCore (G := Γ) D) (r : quotientSmoothCore (G := Γ) K),
      r.1 = q.1 → ‖quotientSmoothCoreJet (G := Γ) K r‖ ≤ C * ‖quotientSmoothCoreJet (G := Γ) D q‖ := by
  obtain ⟨C, hC, hc⟩ := quotientFrameDerivative_compact_norm_bound Γ hD hDc hK
  obtain ⟨N, hN⟩ := compact_orbitMeasure_le hD hDc hK
  refine ⟨(N : ℝ) ^ (1 / 2 : ℝ) + 4 * C, fun q r hr ↦ ?_⟩
  apply quotientEnergyJet_norm_bound (G := Γ) _ _ _ C (Real.rpow_nonneg (by positivity) _) hC
  · change ‖r.2.2.1.toLp r.1‖ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ‖q.2.2.1.toLp q.1‖
    simpa only [Lp.norm_toLp, hr] using memLp_domination_norm hN q.2.2.1
  · change ‖r.2.2.2.1.toLp (quotientFrameDerivative (G := Γ) r.1 1)‖ ≤
      C * (‖q.2.2.2.1.toLp (quotientFrameDerivative (G := Γ) q.1 1)‖ +
        ‖q.2.2.2.2.toLp (quotientFrameDerivative (G := Γ) q.1 Complex.I)‖)
    simpa only [Lp.norm_toLp, hr, norm_one, mul_one] using
      hc q.1 q.2.1 q.2.2.2.1 q.2.2.2.2 1
  · change ‖r.2.2.2.2.toLp (quotientFrameDerivative (G := Γ) r.1 Complex.I)‖ ≤
      C * (‖q.2.2.2.1.toLp (quotientFrameDerivative (G := Γ) q.1 1)‖ +
        ‖q.2.2.2.2.toLp (quotientFrameDerivative (G := Γ) q.1 Complex.I)‖)
    simpa only [Lp.norm_toLp, hr, Complex.norm_I, mul_one] using
      hc q.1 q.2.1 q.2.2.2.1 q.2.2.2.2 Complex.I

theorem quotientSmoothChartMap_norm_bound :
    ∃ C : ℝ, ∀ q : quotientSmoothCore (G := Γ) D,
      ‖quotientSmoothChartMap Γ hD hDc hK q‖ ≤ C * ‖quotientSmoothCoreInclusion (G := Γ) D q‖ := by
  obtain ⟨C, hC⟩ := quotientSmoothCore_sameValue_norm_bound Γ hD hDc hK
  refine ⟨C, fun q ↦ ?_⟩
  rw [quotientSmoothChartMap_norm, quotientSmoothCoreInclusion_norm]
  exact hC q (quotientSmoothCoreRestrict Γ hD hDc hK q)
    (quotientSmoothCoreRestrict_value Γ hD hDc hK q)

/-- Chart restriction on the actual completed quotient energy space. -/
def quotientSobolevChart : quotientSobolev (G := Γ) D →L[ℂ] quotientSobolev (G := Γ) K :=
  (quotientSmoothChartMap Γ hD hDc hK).extendOfNorm (quotientSmoothCoreInclusion (G := Γ) D)

theorem quotientSobolevChart_on_core (q : quotientSmoothCore (G := Γ) D) :
    quotientSobolevChart Γ hD hDc hK (quotientSmoothCoreInclusion (G := Γ) D q) =
      quotientSmoothChartMap Γ hD hDc hK q :=
  LinearMap.extendOfNorm_eq (quotientSmoothCoreInclusion_denseRange D)
    (quotientSmoothChartMap_norm_bound Γ hD hDc hK) q

/-- The value of the chart restriction is the actual automorphic L² lift. -/
theorem quotientSobolevChart_value (u : quotientSobolev (G := Γ) D) :
    automorphicPullback (G := Γ) volume K (quotientSobolevInclusion (G := Γ) K (quotientSobolevChart Γ hD hDc hK u)) =
      quotientCompactLift hD hDc hK (quotientSobolevInclusion (G := Γ) D u) := by
  apply (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u
    (p := fun u ↦ automorphicPullback (G := Γ) volume K
      (quotientSobolevInclusion (G := Γ) K (quotientSobolevChart Γ hD hDc hK u)) =
        quotientCompactLift hD hDc hK (quotientSobolevInclusion (G := Γ) D u))
  · exact isClosed_eq
      ((automorphicPullback (G := Γ) volume K).continuous.comp
        ((quotientSobolevInclusion (G := Γ) K).continuous.comp (quotientSobolevChart Γ hD hDc hK).continuous))
      ((quotientCompactLift hD hDc hK).continuous.comp (quotientSobolevInclusion (G := Γ) D).continuous)
  · intro q
    rw [quotientSobolevChart_on_core]
    let r := quotientSmoothCoreRestrict Γ hD hDc hK q
    have hdom := (compact_orbitMeasure_le hD hDc hK).choose_spec
    have he := Measure.absolutelyContinuous_of_le_smul hdom |>.ae_eq q.2.2.1.coeFn_toLp
    have he' := (quotient_projection_measurePreserving (G := Γ) volume K).quasiMeasurePreserving.ae he
    apply Lp.ext
    have hr := (quotient_projection_measurePreserving (G := Γ) volume K).quasiMeasurePreserving.ae
      r.2.2.1.coeFn_toLp
    filter_upwards [automorphicPullback_apply_ae volume K (r.2.2.1.toLp r.1), hr,
      quotientCompactLift_ae hD hDc hK (q.2.2.1.toLp q.1), he'] with z h₁ h₂ h₃ h₄
    exact (h₁.trans h₂).trans (h₃.trans h₄).symm

/-- Weak first derivatives transport to every compact chart, including charts
crossing any number of fundamental-domain edges. -/
theorem quotientSobolevChart_weakDerivative (u : quotientSobolev (G := Γ) D)
    (φ : hyperbolicSobolevTest K) (i : Fin 2) :
    inner ℂ (hyperbolicGradientTestL2 φ)
      (quotientEnergyGradientComponent (G := Γ) K i (quotientSobolevChart Γ hD hDc hK u).1) +
    inner ℂ (hyperbolicValueTestL2 φ (quotientFrameAxis i))
      (quotientCompactLift hD hDc hK (quotientSobolevInclusion (G := Γ) D u)) = 0 := by
  rw [← quotientSobolevChart_value Γ hD hDc hK]
  exact quotientSobolev_weakDerivative hK.measurableSet (quotientSobolevChart Γ hD hDc hK u) φ i

end SelbergZeta
