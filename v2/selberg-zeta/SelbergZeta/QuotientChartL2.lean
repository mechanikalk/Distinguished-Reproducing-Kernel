import SelbergZeta.QuotientChartBounds

/-!
Bounded L² realization of quotient functions on compact covering-space charts.
The measure domination needed for continuity is derived from proper
discontinuity and a relatively compact fundamental domain.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open MeasureTheory Set
open scoped ENNReal

namespace SelbergZeta

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

def dominatedL2Linear {N : ℕ} (h : ν ≤ (N : ℝ≥0∞) • μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν where
  toFun u := ((Lp.memLp u).of_measure_le_smul (by simp) h).toLp u
  map_add' u v := by
    apply Lp.ext
    have hac := Measure.absolutelyContinuous_of_le_smul h
    filter_upwards [((Lp.memLp (u + v)).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp u).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp v).of_measure_le_smul (by simp) h).coeFn_toLp,
      hac.ae_eq (Lp.coeFn_add u v), Lp.coeFn_add
        (((Lp.memLp u).of_measure_le_smul (by simp) h).toLp u)
        (((Lp.memLp v).of_measure_le_smul (by simp) h).toLp v)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    have hac := Measure.absolutelyContinuous_of_le_smul h
    filter_upwards [((Lp.memLp (c • u)).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp u).of_measure_le_smul (by simp) h).coeFn_toLp,
      hac.ae_eq (Lp.coeFn_smul c u), Lp.coeFn_smul c
        (((Lp.memLp u).of_measure_le_smul (by simp) h).toLp u)] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, RingHom.id_apply]

theorem dominatedL2Linear_norm_le {N : ℕ} (h : ν ≤ (N : ℝ≥0∞) • μ) (u : Lp ℂ 2 μ) :
    ‖dominatedL2Linear h u‖ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ‖u‖ := by
  have hm := eLpNorm_mono_measure (p := 2) (u : X → ℂ) h
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num)] at hm
  simp only [smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hm
  have ht := ENNReal.toReal_mono (by finiteness) hm
  change ‖((Lp.memLp u).of_measure_le_smul (by simp) h).toLp u‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, Lp.norm_def] using ht

def dominatedL2 {N : ℕ} (h : ν ≤ (N : ℝ≥0∞) • μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  (dominatedL2Linear h).mkContinuous ((N : ℝ) ^ (1 / 2 : ℝ))
    (dominatedL2Linear_norm_le h)

theorem dominatedL2_ae {N : ℕ} (h : ν ≤ (N : ℝ≥0∞) • μ) (u : Lp ℂ 2 μ) :
    dominatedL2 h u =ᵐ[ν] u :=
  ((Lp.memLp u).of_measure_le_smul (by simp) h).coeFn_toLp

variable {G : Type*} [Group G] [Countable G] [TopologicalSpace X]
  [MulAction G X] [MeasurableConstSMul G X] [ProperlyDiscontinuousSMul G X]
  [SMulInvariantMeasure G X μ]

def quotientCompactLift {D K : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    Lp ℂ 2 (orbitMeasure (G := G) μ D) →L[ℂ] Lp ℂ 2 (μ.restrict K) :=
  (automorphicPullback (G := G) μ K).toContinuousLinearMap.comp
    (dominatedL2 (compact_orbitMeasure_le hD hDc hK).choose_spec)

theorem quotientCompactLift_ae {D K : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D)) (hK : IsCompact K)
    (u : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    quotientCompactLift hD hDc hK u =ᵐ[μ.restrict K]
      fun x ↦ u (Quotient.mk (MulAction.orbitRel G X) x) := by
  have he := (quotient_projection_measurePreserving (G := G) μ K).quasiMeasurePreserving.ae
    (dominatedL2_ae (compact_orbitMeasure_le hD hDc hK).choose_spec u)
  exact (automorphicPullback_apply_ae μ K _).trans he

/-- Independently constructed chart lifts agree on overlaps. -/
theorem quotientCompactLift_overlap {D K L : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D))
    (hK : IsCompact K) (hL : IsCompact L)
    (u : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    quotientCompactLift hD hDc hK u =ᵐ[μ.restrict (K ∩ L)]
      quotientCompactLift hD hDc hL u := by
  exact ((Measure.restrict_mono_set μ inter_subset_left).absolutelyContinuous.ae_eq
    (quotientCompactLift_ae hD hDc hK u)).trans
      ((Measure.restrict_mono_set μ inter_subset_right).absolutelyContinuous.ae_eq
        (quotientCompactLift_ae hD hDc hL u)).symm

end SelbergZeta
