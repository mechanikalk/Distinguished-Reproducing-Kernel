import Concise.HyperbolicTopology
import Concise.CompactDistance

/-!
Both source-shaped affine metric readouts, with the explicit local scales:
undoubled compact and factor-two noncompact. Each distance is the dist field
of the constructed metric on actual projective rays. Their natural projective
topologies are identified separately below. Independent Riemannian
tensor/path-length compatibility and internal certification remain separate.
-/
noncomputable section
namespace Concise.SignedMetricReadout
open HermitianCycles

abbrev Ball := {u : Affine // Complex.normSq (u 0) + Complex.normSq (u 1) < 1}

def affineModulus (compact : Bool) (u v : Affine) : ℂ :=
  (Complex.normSq (signedDenominator compact u v) : ℂ) /
    (signedDenominator compact u u * signedDenominator compact v v)

theorem affineModulus_eq_pair (compact : Bool) (u v : Affine) :
    affineModulus compact u v = GramTriangle.pairEta compact (affineLift u) (affineLift v) :=
  (GramTriangle.pairEta_affine compact u v).symm

theorem affineLift_nonzero (u : Affine) : affineLift u ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [affineLift] at h0

def compactPoint (u : Affine) : CompactProjectionOptimality.Ray :=
  Projectivization.mk ℂ (affineLift u) (affineLift_nonzero u)

theorem compactPoint_injective : Function.Injective compactPoint := by
  intro u v h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ (affineLift u) (affineLift v)
    (affineLift_nonzero u) (affineLift_nonzero v)).mp h
  have ha0 := congrFun ha 0
  have ha1 : a = 1 := by simpa [affineLift] using ha0
  rw [ha1, one_smul] at ha
  ext i
  fin_cases i
  · simpa [affineLift] using (congrFun ha 1).symm
  · simpa [affineLift] using (congrFun ha 2).symm

def compactDistance (u v : Affine) : ℝ :=
  letI : MetricSpace CompactProjectionOptimality.Ray := CompactDistance.normalizedFSMetric
  dist (compactPoint u) (compactPoint v)

def noncompactDistance (u v : Ball) : ℝ :=
  letI : MetricSpace HyperbolicMetric.PositiveRay := HyperbolicMetric.positiveMetric
  dist (HyperbolicMetric.affinePoint u.val u.property)
    (HyperbolicMetric.affinePoint v.val v.property)

theorem compact_distance_branch (u v : Affine) :
    0 ≤ compactDistance u v ∧ compactDistance u v ≤ Real.pi / 2 :=
  CompactDistance.normalizedFS_branch (compactPoint u) (compactPoint v)

theorem compact_natural_topology :
    CompactDistance.normalizedFSMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      CompactAngularTopology.quotientTopology :=
  CompactDistance.normalizedFS_topology

theorem noncompact_natural_topology :
    HyperbolicMetric.positiveMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      HyperbolicTopology.ambientSubspaceTopology :=
  HyperbolicTopology.ambientSubspaceTopology_eq_metricTopology.symm

/-- The compact source equation retains the full real-valued complex content. -/
theorem compact_metric_readout (u v : Affine) :
    ((Real.cos (compactDistance u v) ^ 2 : ℝ) : ℂ) = affineModulus true u v := by
  rw [affineModulus_eq_pair, CompactProjectionOptimality.pairEta_eq_realPair]
  have h := CompactDistance.cos_sq_normalizedFS (compactPoint u) (compactPoint v)
  rw [compactPoint, compactPoint, CompactProjectionOptimality.overlap_mk] at h
  exact congrArg (fun r : ℝ => (r : ℂ)) h

/-- The hyperbolic source equation holds on exactly the legal affine ball. -/
theorem noncompact_metric_readout (u v : Ball) :
    ((Real.cosh (noncompactDistance u v / 2) ^ 2 : ℝ) : ℂ) =
      affineModulus false u.val v.val := by
  rw [affineModulus_eq_pair, HyperbolicPositiveCone.pairEta_eq_realPair]
  have h := HyperbolicMetric.cosh_readout
    (HyperbolicMetric.affinePoint u.val u.property)
    (HyperbolicMetric.affinePoint v.val v.property)
  exact congrArg (fun r : ℝ => (r : ℂ)) h

theorem noncompact_distance_nonneg (u v : Ball) : 0 ≤ noncompactDistance u v :=
  HyperbolicMetric.distance_nonneg _ _

/-- The nonnegative branch fixes the hyperbolic distance scale uniquely from
the source readout. The constructed metric above does not assume this law. -/
theorem noncompact_distance_unique (u v : Ball) (d : ℝ) (hd : 0 ≤ d)
    (hcos : ((Real.cosh (d / 2) ^ 2 : ℝ) : ℂ) = affineModulus false u.val v.val) :
    d = noncompactDistance u v := by
  rw [affineModulus_eq_pair, HyperbolicPositiveCone.pairEta_eq_realPair] at hcos
  have he := Complex.ofReal_injective hcos
  have hc : Real.cosh (d / 2) =
      Real.sqrt (HyperbolicPositiveCone.realPair (affineLift u.val) (affineLift v.val)) := by
    rw [← he, Real.sqrt_sq (Real.cosh_pos (d / 2)).le]
  have hi : d / 2 = Real.arcosh
      (Real.sqrt (HyperbolicPositiveCone.realPair (affineLift u.val) (affineLift v.val))) := by
    rw [← hc, Real.arcosh_cosh (div_nonneg hd (by norm_num))]
  change d = 2 * Real.arcosh
    (Real.sqrt (HyperbolicPositiveCone.realPair (affineLift u.val) (affineLift v.val)))
  linarith

/-- Both clauses of CDI300–310 for the constructed projective metric
presentations. The two chart domains and their distance scales stay distinct. -/
theorem metric_readout :
    (∀ u v : Ball, ((Real.cosh (noncompactDistance u v / 2) ^ 2 : ℝ) : ℂ) =
      affineModulus false u.val v.val) ∧
    (∀ u v : Affine, ((Real.cos (compactDistance u v) ^ 2 : ℝ) : ℂ) =
      affineModulus true u v) :=
  ⟨noncompact_metric_readout, compact_metric_readout⟩

end Concise.SignedMetricReadout
