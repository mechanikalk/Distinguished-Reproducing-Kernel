import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse
import Drk.Papers.NoFreeParameters.RealGeneratedScalarReadout
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Real metric scalar readouts of the SAME actual reproductive response.

The scalar is calculated by pairing a produced increment with its own actual
first variation. A local maintained chart metric supplies its nonzero first
variation from a nonzero admitted input variation; neither a scalar response,
complex field, Euler generator, nor rank-one premise is supplied.

The differentiable real chart and preservation of its distances remain
construction obligations. In particular, kernel-metric preservation has not
silently been identified with distance preservation on every whole-state chart.
The resulting scalar is indexed by the input variation. Its full-input
covariance transports that variation too; it is not automatically an invariant
primitive boundary functional. Recursive statements use the same actual
successor and its derivative composition, not a separately chosen flow.
-/

noncomputable section
namespace Drk.FPL.RealReproductiveScalar

open Drk.DRK WholeStateResponse RecursiveResponse Filter Topology

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real covector constructed from the actual output differential. -/
-- Review role: SUPPORT | RealReproductiveScalar.readout
def readout (P : ClosureProposal Kernel E) (s v : E) : E →L[ℝ] ℝ :=
  innerSL ℝ (response P s v)

/-- Measure the produced increment in its actual response direction. -/
-- Review role: SUPPORT | RealReproductiveScalar.scalar
def scalar (P : ClosureProposal Kernel E) (s v x : E) : ℝ :=
  readout P s v (P.successor x - P.successor s)

/-- The derivative is a squared real norm; no scalar first variation is assumed. -/
-- Review role: MAIN | RealReproductiveScalar.scalar_curve_derivative
theorem scalar_curve_derivative (P : ClosureProposal Kernel E)
    {s v : E} (hdiff : DifferentiableAt ℝ P.successor s)
    {curve : ℝ → E} (hbase : curve 0 = s) (hcurve : HasDerivAt curve v 0) :
    HasDerivAt (fun t => scalar P s v (curve t)) (‖response P s v‖ ^ 2) 0 := by
  have hf : HasFDerivAt P.successor (response P s) (curve 0) := by
    simpa only [hbase] using hdiff.hasFDerivAt
  have h := (readout P s v).hasFDerivAt.comp_hasDerivAt 0
    ((hf.comp_hasDerivAt 0 hcurve).sub_const (P.successor s))
  simpa [scalar, readout, real_inner_self_eq_norm_sq] using h

/-- The maintained actual metric supplies nonvanishing. Only the admitted
input velocity, not an independent produced or scalar response, is nonzero. -/
-- Review role: MAIN | RealReproductiveScalar.scalar_witness_of_metric
theorem scalar_witness_of_metric (P : ClosureProposal Kernel E)
    {s v : E} (hdiff : DifferentiableAt ℝ P.successor s)
    (hmetric : ∀ᶠ x in 𝓝 s, ‖P.successor x - P.successor s‖ = ‖x - s‖)
    {curve : ℝ → E} (hbase : curve 0 = s) (hcurve : HasDerivAt curve v 0)
    (hv : v ≠ 0) :
    HasDerivAt (fun t => scalar P s v (curve t)) (‖v‖ ^ 2) 0 ∧ 0 < ‖v‖ ^ 2 := by
  refine ⟨?_, sq_pos_of_pos (norm_pos_iff.mpr hv)⟩
  simpa only [response_norm_preserved P hdiff hmetric v] using
    scalar_curve_derivative P hdiff hbase hcurve

/-- Obtain the curve from the existing admitted-variation interface. -/
-- Review role: BRIDGE | RealReproductiveScalar.admitted_scalar_witness
theorem admitted_scalar_witness (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    {s v : E} (hadm : AdmittedVariation P D s v)
    (hdiff : DifferentiableAt ℝ P.successor s)
    (hmetric : ∀ᶠ x in 𝓝 s, ‖P.successor x - P.successor s‖ = ‖x - s‖)
    (hv : v ≠ 0) :
    ∃ curve : ℝ → E, curve 0 = s ∧ HasDerivAt curve v 0 ∧
      (∀ᶠ t in 𝓝 0, D.admitted (curve t)) ∧
      HasDerivAt (fun t => scalar P s v (curve t)) (‖v‖ ^ 2) 0 ∧ 0 < ‖v‖ ^ 2 := by
  obtain ⟨curve, hbase, hcurve, hstates⟩ := hadm
  exact ⟨curve, hbase, hcurve, hstates,
    scalar_witness_of_metric P hdiff hmetric hbase hcurve hv⟩

/-- Differentiate already calculated actual-output covariance. -/
-- Review role: BRIDGE | RealReproductiveScalar.response_transport
theorem response_transport (P : ClosureProposal Kernel E) (U : E ≃ₗᵢ[ℝ] E)
    (hcov : ∀ x, P.successor (U x) = U (P.successor x))
    {s : E} (hs : DifferentiableAt ℝ P.successor s)
    (hUs : DifferentiableAt ℝ P.successor (U s)) (v : E) :
    response P (U s) (U v) = U (response P s v) := by
  have hleft := hUs.hasFDerivAt.comp s U.toContinuousLinearEquiv.hasFDerivAt
  have hright := (U.toContinuousLinearEquiv.hasFDerivAt.comp s hs.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hcov)
  exact congrArg (fun T : E →L[ℝ] E => T v) (hleft.unique hright)

/-- The scalar is natural with the ENTIRE input, including the varied direction. -/
-- Review role: MAIN | RealReproductiveScalar.scalar_transport
theorem scalar_transport (P : ClosureProposal Kernel E) (U : E ≃ₗᵢ[ℝ] E)
    (hcov : ∀ x, P.successor (U x) = U (P.successor x))
    {s : E} (hs : DifferentiableAt ℝ P.successor s)
    (hUs : DifferentiableAt ℝ P.successor (U s)) (v x : E) :
    scalar P (U s) (U v) (U x) = scalar P s v x := by
  simp only [scalar, readout, innerSL_apply_apply, response_transport P U hcov hs hUs,
    hcov, ← map_sub, U.inner_map_map]

/-- Even at a fixed whole input, the constructed readout is invariant exactly
when its selected admitted variation is fixed. This is not implied by metric
preservation or covariance of a family of readouts. -/
-- Review role: MAIN | RealReproductiveScalar.readout_invariant_iff_variation_fixed
theorem readout_invariant_iff_variation_fixed
    (P : ClosureProposal Kernel E) (U : E ≃ₗᵢ[ℝ] E)
    (hcov : ∀ x, P.successor (U x) = U (P.successor x))
    {s : E} (hfix : U s = s) (hs : DifferentiableAt ℝ P.successor s)
    (hmetric : ∀ᶠ x in 𝓝 s, ‖P.successor x - P.successor s‖ = ‖x - s‖)
    (v : E) :
    (∀ w, readout P s v (U w) = readout P s v w) ↔ U v = v := by
  change (∀ w, RealGeneratedScalarReadout.responseReadout (response P s v) (U w) =
    RealGeneratedScalarReadout.responseReadout (response P s v) w) ↔ _
  rw [RealGeneratedScalarReadout.response_readout_invariant_iff]
  have hUs : DifferentiableAt ℝ P.successor (U s) := by simpa only [hfix] using hs
  have ht := response_transport P U hcov hs hUs v
  rw [hfix] at ht
  constructor
  · intro h
    exact response_injective P hs hmetric (ht.trans h)
  · intro h
    simpa only [h] using ht.symm

/-- Recursion supplies a nonzero metric scalar at every renewed event, using
the SAME transported variation and the SAME successor. -/
-- Review role: MAIN | RealReproductiveScalar.recursive_scalar_witness
theorem recursive_scalar_witness (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ P.successor s)
    (hmetric : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖)
    {s v : E} (hadm : AdmittedVariation P D s v) (hv : v ≠ 0) (n : ℕ) :
    ∃ curve : ℝ → E, curve 0 = orbit P n s ∧
      HasDerivAt curve (transport P n s v) 0 ∧
      (∀ᶠ t in 𝓝 0, D.admitted (curve t)) ∧
      HasDerivAt (fun t => scalar P (orbit P n s) (transport P n s v) (curve t))
        (‖v‖ ^ 2) 0 ∧ 0 < ‖v‖ ^ 2 := by
  have hnext := hadm.iterate B hdiff n
  have hne := transport_ne_zero P D B hdiff hmetric hadm.admitted hv n
  have h := admitted_scalar_witness P D hnext
    (hdiff _ hnext.admitted) (hmetric _ hnext.admitted) hne
  simpa only [transport_norm P D B hdiff hmetric hadm.admitted n v] using h

end Drk.FPL.RealReproductiveScalar
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
