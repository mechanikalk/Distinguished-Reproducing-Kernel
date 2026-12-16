import CH2PositiveRayMetric
import Concise.CompactDistance

/-!
Both source-shaped affine metric readouts, with the explicit local scales:
undoubled compact and factor-two noncompact. Each distance is the dist field
of the constructed metric on actual projective rays. This scratch assembly
does not assert noncompact natural-topology or Riemannian compatibility, or
internal certification of the geometric statement.
-/
noncomputable section
namespace Concise.SignedMetricReadoutDraft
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

def compactDistance (u v : Affine) : ℝ :=
  letI : MetricSpace CompactProjectionOptimality.Ray := CompactDistance.normalizedFSMetric
  dist (compactPoint u) (compactPoint v)

def noncompactDistance (u v : Ball) : ℝ :=
  letI : MetricSpace PositiveRayMetricDraft.PositiveRay := PositiveRayMetricDraft.positiveMetric
  dist (PositiveRayMetricDraft.affinePoint u.val u.property)
    (PositiveRayMetricDraft.affinePoint v.val v.property)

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
  rw [affineModulus_eq_pair, PositiveConeDraft.pairEta_eq_realPair]
  have h := PositiveRayMetricDraft.cosh_readout
    (PositiveRayMetricDraft.affinePoint u.val u.property)
    (PositiveRayMetricDraft.affinePoint v.val v.property)
  exact congrArg (fun r : ℝ => (r : ℂ)) h

/-- Both clauses of CDI300–310 for the constructed projective metric
presentations. The two chart domains and their distance scales stay distinct. -/
theorem metric_readout :
    (∀ u v : Ball, ((Real.cosh (noncompactDistance u v / 2) ^ 2 : ℝ) : ℂ) =
      affineModulus false u.val v.val) ∧
    (∀ u v : Affine, ((Real.cos (compactDistance u v) ^ 2 : ℝ) : ℂ) =
      affineModulus true u v) :=
  ⟨noncompact_metric_readout, compact_metric_readout⟩

end Concise.SignedMetricReadoutDraft
