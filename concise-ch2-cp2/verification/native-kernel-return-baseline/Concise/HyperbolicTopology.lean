import Concise.HyperbolicBallEstimate
import Concise.CompactAngularTopology
import Mathlib.Topology.Homeomorph.Lemmas

/-! Natural topology comparison for actual positive projective rays.
The positive-vector quotient, ambient projective subspace and metric topologies
are separately defined; no equality between them is a premise. -/
noncomputable section
namespace Concise.HyperbolicTopology
open HermitianCycles HyperbolicPositiveCone HyperbolicTriangle HyperbolicMetric
open Topology
open scoped Topology

abbrev Ball := {u : Affine // Complex.normSq (u 0) + Complex.normSq (u 1) < 1}
abbrev PositiveVector := {x : Homogeneous // Positive x}
abbrev NonzeroVector := {x : Homogeneous // x ≠ 0}

def chartRaw (x : Homogeneous) : Affine := ![x 1 / x 0, x 2 / x 0]

theorem normalized_chart (x : Homogeneous) (hx : x 0 ≠ 0) :
    (x 0)⁻¹ • x = affineLift (chartRaw x) := by
  ext i
  fin_cases i <;> simp [chartRaw, affineLift, Pi.smul_apply, smul_eq_mul, hx, div_eq_mul_inv] <;> ring

theorem chartRaw_ball (x : Homogeneous) (hx : Positive x) :
    Complex.normSq (chartRaw x 0) + Complex.normSq (chartRaw x 1) < 1 := by
  have hp := positive_smul ((x 0)⁻¹) (inv_ne_zero (positive_time_ne_zero x hx)) x hx
  rw [normalized_chart x (positive_time_ne_zero x hx)] at hp
  exact (positive_affineLift_iff (chartRaw x)).mp hp

def vectorChart (x : PositiveVector) : Ball := ⟨chartRaw x.val, chartRaw_ball x.val x.property⟩
def vectorProjection (x : PositiveVector) : PositiveRay := mk x.val x.property
def ballProjection (u : Ball) : PositiveRay := affinePoint u.val u.property

theorem projection_vectorChart (x : PositiveVector) :
    ballProjection (vectorChart x) = vectorProjection x := by
  apply Subtype.ext
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨(x.val 0)⁻¹, normalized_chart x.val (positive_time_ne_zero x.val x.property)⟩

theorem ballProjection_injective : Function.Injective ballProjection := by
  intro u v h
  apply Subtype.ext
  exact affinePoint_injective u.val v.val u.property v.property h

theorem ballProjection_surjective : Function.Surjective ballProjection := by
  intro X
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  exact ⟨vectorChart ⟨x, hx⟩, projection_vectorChart ⟨x, hx⟩⟩

def chartEquiv : Ball ≃ PositiveRay := Equiv.ofBijective ballProjection
  ⟨ballProjection_injective, ballProjection_surjective⟩

@[simp] theorem chartEquiv_apply (u : Ball) : chartEquiv u = ballProjection u := rfl

@[simp] theorem inverse_vectorProjection (x : PositiveVector) :
    chartEquiv.symm (vectorProjection x) = vectorChart x :=
  chartEquiv.symm_apply_eq.mpr (projection_vectorChart x).symm

@[reducible] def positiveQuotientTopology : TopologicalSpace PositiveRay :=
  TopologicalSpace.coinduced vectorProjection inferInstance

@[reducible] def ambientSubspaceTopology : TopologicalSpace PositiveRay :=
  TopologicalSpace.induced Subtype.val CompactAngularTopology.quotientTopology

@[reducible] def metricTopology : TopologicalSpace PositiveRay :=
  positiveMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem continuous_energy : Continuous energy := by
  unfold energy tailEnergy
  fun_prop

theorem continuous_affineLift : Continuous affineLift := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun _ : Affine => (1 : ℂ)); exact continuous_const
  · change Continuous (fun u : Affine => u 0); exact continuous_apply 0
  · change Continuous (fun u : Affine => u 1); exact continuous_apply 1

theorem continuous_vectorChart : Continuous vectorChart := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply 1).comp continuous_subtype_val).div
      ((continuous_apply 0).comp continuous_subtype_val)
      (fun x => positive_time_ne_zero x.val x.property)
  · exact ((continuous_apply 2).comp continuous_subtype_val).div
      ((continuous_apply 0).comp continuous_subtype_val)
      (fun x => positive_time_ne_zero x.val x.property)

theorem continuous_ballProjection_quotient :
    Continuous[inferInstance, positiveQuotientTopology] ballProjection := by
  letI : TopologicalSpace PositiveRay := positiveQuotientTopology
  have hs : Continuous (fun u : Ball =>
      (⟨affineLift u.val, (positive_affineLift_iff u.val).mpr u.property⟩ : PositiveVector)) :=
    (continuous_affineLift.comp continuous_subtype_val).subtype_mk _
  have hp : Continuous vectorProjection := continuous_coinduced_rng
  exact hp.comp hs

theorem continuous_inverse_quotient :
    Continuous[positiveQuotientTopology, inferInstance] chartEquiv.symm := by
  apply continuous_coinduced_dom.mpr
  change Continuous (fun x : PositiveVector => chartEquiv.symm (vectorProjection x))
  simpa only [inverse_vectorProjection] using continuous_vectorChart

def quotientBallHomeomorph : @Homeomorph Ball PositiveRay inferInstance positiveQuotientTopology := by
  letI : TopologicalSpace PositiveRay := positiveQuotientTopology
  exact { chartEquiv with
    continuous_toFun := continuous_ballProjection_quotient
    continuous_invFun := continuous_inverse_quotient }

theorem continuous_ballProjection_metric :
    Continuous[inferInstance, metricTopology] ballProjection := by
  letI : MetricSpace PositiveRay := positiveMetric
  apply continuous_iff_continuous_dist.mpr
  change Continuous (fun z : Ball × Ball =>
    2 * Real.arcosh (Real.sqrt (realPair (affineLift z.1.val) (affineLift z.2.val))))
  have hl : Continuous (fun u : Ball => affineLift u.val) :=
    continuous_affineLift.comp continuous_subtype_val
  have he : Continuous (fun u : Ball => energy (affineLift u.val)) := continuous_energy.comp hl
  have hn : Continuous (fun z : Ball × Ball =>
      Complex.normSq (signedHermitian false (affineLift z.1.val) (affineLift z.2.val))) := by
    have hL (i : Fin 2) : Continuous (fun z : Ball × Ball => z.1.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have hR (i : Fin 2) : Continuous (fun z : Ball × Ball => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    apply Complex.continuous_normSq.comp
    dsimp [signedHermitian, affineLift]
    exact continuous_const.add (continuous_const.mul
      (((hL 0).mul (Complex.continuous_conj.comp (hR 0))).add
        ((hL 1).mul (Complex.continuous_conj.comp (hR 1)))))
  have hr : Continuous (fun z : Ball × Ball => realPair (affineLift z.1.val) (affineLift z.2.val)) :=
    hn.div (he.fst'.mul he.snd') (fun z => mul_ne_zero
      (ne_of_gt ((positive_affineLift_iff z.1.val).mpr z.1.property))
      (ne_of_gt ((positive_affineLift_iff z.2.val).mpr z.2.property)))
  have ha := Real.continuousOn_arcosh.comp_continuous (Real.continuous_sqrt.comp hr)
    (fun z => pairArg_ge_one (affineLift z.1.val) (affineLift z.2.val)
      ((positive_affineLift_iff z.1.val).mpr z.1.property)
      ((positive_affineLift_iff z.2.val).mpr z.2.property))
  exact continuous_const.mul ha

theorem coordinate_bound (X Y : PositiveRay) :
    dist (chartEquiv.symm X).val (chartEquiv.symm Y).val ≤ Real.sinh (distance X Y / 2) := by
  have h := HyperbolicBallEstimate.coordinate_norm_le_sinh_distance
    (chartEquiv.symm X).val (chartEquiv.symm Y).val
    (chartEquiv.symm X).property (chartEquiv.symm Y).property
  rw [norm_sub_rev] at h
  change ‖(chartEquiv.symm X).val - (chartEquiv.symm Y).val‖ ≤
    Real.sinh (distance (ballProjection (chartEquiv.symm X))
      (ballProjection (chartEquiv.symm Y)) / 2) at h
  simpa only [← chartEquiv_apply, Equiv.apply_symm_apply, dist_eq_norm] using h

theorem continuous_inverse_metric :
    Continuous[metricTopology, inferInstance] chartEquiv.symm := by
  letI : MetricSpace PositiveRay := positiveMetric
  have h : Continuous (fun X : PositiveRay => (chartEquiv.symm X).val) := by
    apply continuous_iff_continuousAt.mpr
    intro Y
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun X => dist_nonneg) (fun X => coordinate_bound X Y)
    have hc : Continuous (fun X : PositiveRay => Real.sinh (distance X Y / 2)) := by
      change Continuous (fun X : PositiveRay => Real.sinh (dist X Y / 2))
      fun_prop
    simpa only [distance_self, zero_div, Real.sinh_zero] using hc.tendsto Y
  exact h.subtype_mk (fun X => (chartEquiv.symm X).property)

def metricBallHomeomorph : @Homeomorph Ball PositiveRay inferInstance metricTopology := by
  letI : MetricSpace PositiveRay := positiveMetric
  exact { chartEquiv with
    continuous_toFun := continuous_ballProjection_metric
    continuous_invFun := continuous_inverse_metric }

theorem positiveQuotientTopology_eq_metricTopology : positiveQuotientTopology = metricTopology := by
  have hf : Continuous[positiveQuotientTopology, metricTopology] (@id PositiveRay) := by
    apply continuous_coinduced_dom.mpr
    letI : MetricSpace PositiveRay := positiveMetric
    have h := continuous_ballProjection_metric.comp continuous_vectorChart
    simpa only [Function.comp_def, projection_vectorChart] using h
  have hb : Continuous[metricTopology, positiveQuotientTopology] (@id PositiveRay) := by
    have h := @Continuous.comp PositiveRay Ball PositiveRay metricTopology inferInstance
      positiveQuotientTopology chartEquiv.symm ballProjection
      continuous_ballProjection_quotient continuous_inverse_metric
    simpa only [Function.comp_def, ← chartEquiv_apply, Equiv.apply_symm_apply] using h
  exact le_antisymm (continuous_id_iff_le.mp hf) (continuous_id_iff_le.mp hb)

theorem nonzero_projection_quotient :
    @IsQuotientMap NonzeroVector Ray inferInstance CompactAngularTopology.quotientTopology
      (Projectivization.mk' ℂ) := by
  letI : TopologicalSpace Ray := CompactAngularTopology.quotientTopology
  refine ⟨?_, rfl⟩
  intro X
  induction X using Projectivization.ind with
  | h x hx => exact ⟨⟨x, hx⟩, rfl⟩

theorem positive_mk_iff (x : NonzeroVector) :
    HasPositiveRepresentative (Projectivization.mk' ℂ x) ↔ Positive x.val := by
  constructor
  · intro h
    exact positive_of_mk_eq x.val x.property ⟨_, h⟩ rfl
  · intro h
    exact ⟨x.val, h, rfl⟩

/-- Positivity defines an open subset in the independent full projective
quotient topology, before referring to the hyperbolic metric. -/
theorem positive_locus_open :
    @IsOpen Ray CompactAngularTopology.quotientTopology {X | HasPositiveRepresentative X} := by
  letI : TopologicalSpace Ray := CompactAngularTopology.quotientTopology
  apply nonzero_projection_quotient.isOpen_preimage.mp
  change IsOpen {x : NonzeroVector | HasPositiveRepresentative (Projectivization.mk' ℂ x)}
  simp_rw [positive_mk_iff]
  exact isOpen_lt continuous_const (continuous_energy.comp continuous_subtype_val)

abbrev RestrictedVector :=
  {x : NonzeroVector // HasPositiveRepresentative (Projectivization.mk' ℂ x)}

def restrictedToPositive (x : RestrictedVector) : PositiveVector :=
  ⟨x.val.val, (positive_mk_iff x.val).mp x.property⟩

theorem continuous_restrictedToPositive : Continuous restrictedToPositive :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_vectorProjection_ambient :
    Continuous[inferInstance, ambientSubspaceTopology] vectorProjection := by
  letI : TopologicalSpace Ray := CompactAngularTopology.quotientTopology
  have hi : Continuous (fun x : PositiveVector =>
      (⟨x.val, positive_nonzero x.val x.property⟩ : NonzeroVector)) :=
    continuous_subtype_val.subtype_mk _
  have h := nonzero_projection_quotient.continuous.comp hi
  exact h.subtype_mk (fun x => (vectorProjection x).property)

/-- Restriction to the open positive locus yields exactly the positive-vector
quotient topology; ambient-subspace equality is derived separately. -/
theorem vectorProjection_ambient_quotient :
    @IsQuotientMap PositiveVector PositiveRay inferInstance ambientSubspaceTopology vectorProjection := by
  letI : TopologicalSpace Ray := CompactAngularTopology.quotientTopology
  have hr := nonzero_projection_quotient.restrictPreimage_isOpen positive_locus_open
  change IsQuotientMap (vectorProjection ∘ restrictedToPositive) at hr
  exact IsQuotientMap.of_comp continuous_restrictedToPositive continuous_vectorProjection_ambient hr

theorem ambientSubspaceTopology_eq_positiveQuotientTopology :
    ambientSubspaceTopology = positiveQuotientTopology := by
  letI : TopologicalSpace Ray := CompactAngularTopology.quotientTopology
  exact vectorProjection_ambient_quotient.eq_coinduced

/-- The actual positive-ray metric has precisely the natural ambient
projective-subspace topology, without a topology-compatibility premise. -/
theorem ambientSubspaceTopology_eq_metricTopology : ambientSubspaceTopology = metricTopology :=
  ambientSubspaceTopology_eq_positiveQuotientTopology.trans positiveQuotientTopology_eq_metricTopology

end Concise.HyperbolicTopology
