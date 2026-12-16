import Concise.CompactAngularDistance
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The natural projective quotient topology is defined independently by
coinduction from nonzero vectors. The angular metric is constructed independently of this topology. -/
noncomputable section
namespace Concise.CompactAngularTopology
open Concise CompactProjectionOptimality HermitianCycles QuadranceSpread
open CompactAngularDistance Topology
open scoped InnerProductSpace Topology

abbrev Nonzero := {x : Homogeneous // x ≠ 0}

@[reducible] def quotientTopology : TopologicalSpace Ray :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

@[reducible] def angularTopology : TopologicalSpace Ray := angularMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace


/-- The natural topology uses only the original nonzero-vector projection. -/
theorem continuous_projection_quotient :
    Continuous[inferInstance, quotientTopology] (Projectivization.mk' ℂ : Nonzero → Ray) :=
  continuous_coinduced_rng

theorem continuous_feature : Continuous feature :=
  PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)

/-- Continuity into the independently constructed angular metric follows from
its explicit pair-distance formula, with nonzero denominator on the domain. -/
theorem continuous_projection_angular :
    Continuous[inferInstance, angularTopology] (Projectivization.mk' ℂ : Nonzero → Ray) := by
  letI : MetricSpace Ray := angularMetric
  apply continuous_iff_continuous_dist.mpr
  change Continuous fun z : Nonzero × Nonzero =>
    angularDistance (Projectivization.mk' ℂ z.1) (Projectivization.mk' ℂ z.2)
  simp only [Projectivization.mk'_eq_mk, angularDistance_mk, vectorAngle_ratio]
  have hf : Continuous (fun x : Nonzero => feature x.val) :=
    continuous_feature.comp continuous_subtype_val
  have hi : Continuous (fun z : Nonzero × Nonzero => signedHermitian true z.1.val z.2.val) := by
    simp_rw [pairing_eq_inner]
    exact hf.snd'.inner hf.fst'
  apply Real.continuous_arccos.comp
  exact hi.norm.div (hf.fst'.norm.mul hf.snd'.norm) (fun z =>
    mul_ne_zero (norm_ne_zero_iff.mpr (feature_ne_zero z.1.val z.1.property))
      (norm_ne_zero_iff.mpr (feature_ne_zero z.2.val z.2.property)))

/-- The identity has a genuinely different topology in its domain and codomain. -/
theorem continuous_identity : Continuous[quotientTopology, angularTopology] (@id Ray) :=
  continuous_coinduced_dom.mpr continuous_projection_angular

abbrev UnitSphere := Metric.sphere (0 : E) 1

theorem sphere_vector_nonzero (u : UnitSphere) : WithLp.ofLp u.val ≠ (0 : Homogeneous) := by
  intro h
  have hz : u.val = 0 := by
    simpa using congrArg (WithLp.toLp 2) h
  have hn : ‖u.val‖ = 1 := by simp
  simp [hz] at hn

def sphereToNonzero (u : UnitSphere) : Nonzero :=
  ⟨WithLp.ofLp u.val, sphere_vector_nonzero u⟩

theorem continuous_sphereToNonzero : Continuous sphereToNonzero :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℂ)).comp continuous_subtype_val).subtype_mk _

def sphereProjection (u : UnitSphere) : Ray := Projectivization.mk' ℂ (sphereToNonzero u)

theorem sphereProjection_surjective : Function.Surjective sphereProjection := by
  intro X
  induction X using Projectivization.ind with
  | h x hx =>
    let a : ℂ := (‖feature x‖ : ℂ)⁻¹
    let u : UnitSphere := ⟨a • feature x, by
      simpa [a] using (norm_smul_inv_norm (𝕜 := ℂ) (feature_ne_zero x hx))⟩
    refine ⟨u, ?_⟩
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨a, rfl⟩

theorem continuous_sphereProjection :
    Continuous[inferInstance, quotientTopology] sphereProjection := by
  letI : TopologicalSpace Ray := quotientTopology
  exact continuous_projection_quotient.comp continuous_sphereToNonzero

/-- Compactness comes from a continuous, surjective normalized unit-sphere
projection, independently of the angular metric topology. -/
theorem quotient_compact : @CompactSpace Ray quotientTopology := by
  letI : TopologicalSpace Ray := quotientTopology
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hc := isCompact_range continuous_sphereProjection
  rw [sphereProjection_surjective.range_eq] at hc
  exact ⟨hc⟩

theorem angular_hausdorff : @T2Space Ray angularTopology := by
  letI : MetricSpace Ray := angularMetric
  infer_instance

/-- Compact-to-Hausdorff transport proves that the two independently defined
topologies coincide; no quotient compatibility is built into angularMetric. -/
theorem quotientTopology_eq_angularTopology : quotientTopology = angularTopology := by
  apply le_antisymm (continuous_id_iff_le.mp continuous_identity)
  apply continuous_id_iff_le.mp
  exact @Continuous.continuous_symm_of_equiv_compact_to_t2 Ray Ray
    quotientTopology angularTopology quotient_compact angular_hausdorff
    (Equiv.refl Ray) continuous_identity

/-- Explicit identity homeomorphism with both endpoint topologies retained. -/
def quotientAngularHomeomorph : @Homeomorph Ray Ray quotientTopology angularTopology :=
  @Continuous.homeoOfEquivCompactToT2 Ray Ray quotientTopology angularTopology
    quotient_compact angular_hausdorff (Equiv.refl Ray) continuous_identity

@[simp] theorem quotientAngularHomeomorph_apply (X : Ray) : quotientAngularHomeomorph X = X := rfl

/-- The original nonzero-vector projection is a quotient map for the angular
topology, as a derived conclusion rather than a metric-constructor premise. -/
theorem angular_projection_quotient :
    @IsQuotientMap Nonzero Ray inferInstance angularTopology (Projectivization.mk' ℂ) := by
  rw [← quotientTopology_eq_angularTopology]
  letI : TopologicalSpace Ray := quotientTopology
  refine ⟨?_, rfl⟩
  intro X
  induction X using Projectivization.ind with
  | h x hx => exact ⟨⟨x, hx⟩, rfl⟩

end Concise.CompactAngularTopology
