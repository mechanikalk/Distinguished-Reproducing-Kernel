-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointFiniteObstruction
import Drk.Papers.NoFreeParameters.EvaluationKernelReproduction

/-!
Connect the literal octonionic endpoint to the actual real evaluation-adjoint
kernel API. The value fiber is the whole eight-dimensional Euclidean space.
The real unit is only a test vector: neither evaluation nor its adjoint is
required to preserve its line, and all eight coordinates of the kernel remain.

Adjointness itself gives the Gram of the actual sections E_a* 1. Consequently
the seventeen-point negative Gram excludes the displayed literal endpoint
before any sampling measure or convolution identity is required. The remaining
hypothesis is precisely the identification of E_a E_b* with the specified
ordered octonionic kernel; no assertion identifies every O candidate with it.

This uses EvaluationKernelReproduction's real operator-valued API directly.
KernelRealization is a complex scalar API; no substitution of an octonionic
scalar field into that interface is made here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicEvaluationReproduction
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction

/-- The full real octonionic value fiber, with its Euclidean Hilbert metric. -/
-- Review role: SUPPORT | OctonionicEvaluationReproduction.Value
abbrev Value := EuclideanSpace ℝ (Fin 8)

/-- Only strictly interior source labels are needed. -/
-- Review role: SUPPORT | OctonionicEvaluationReproduction.Ball
abbrev Ball := {q : Horizontal // normSq q < 1}

-- Review role: SUPPORT | OctonionicEvaluationReproduction.ballProbe
def ballProbe (a : Packet) : Ball := ⟨probe a, probes_inside a⟩

/-- Octonionic coordinates exhaust the full value fiber. -/
-- Review role: BRIDGE | OctonionicEvaluationReproduction.euclidean_surjective
theorem euclidean_surjective : Function.Surjective euclidean := by
  intro v
  refine ⟨(v 0, fun i => v i.succ), ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Testing a full value against the real unit extracts its real coordinate. -/
-- Review role: BRIDGE | OctonionicEvaluationReproduction.unit_pairing
theorem unit_pairing (q : Horizontal) :
    inner ℝ (euclidean OctonionicCubicEndpoint.one) (euclidean q) = q.1 := by
  rw [PiLp.inner_apply]
  simp [euclidean, coordinate, OctonionicCubicEndpoint.one, Fin.sum_univ_succ]

/-- These are the actual adjoint evaluation sections in the common Hilbert
carrier. The identity follows solely from real Hilbert adjointness. -/
-- Review role: BRIDGE | OctonionicEvaluationReproduction.unit_section_pairing
theorem unit_section_pairing {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : X → H →L[ℝ] Value) (a b : X) :
    inner ℝ ((E a).adjoint (euclidean OctonionicCubicEndpoint.one))
      ((E b).adjoint (euclidean OctonionicCubicEndpoint.one)) =
    inner ℝ (euclidean OctonionicCubicEndpoint.one)
      (EvaluationKernelReproduction.kernel E a b
        (euclidean OctonionicCubicEndpoint.one)) := by
  exact ContinuousLinearMap.adjoint_inner_left (E a)
    ((E b).adjoint (euclidean OctonionicCubicEndpoint.one))
    (euclidean OctonionicCubicEndpoint.one)

/-- Even the unit column of an actual evaluation-adjoint kernel cannot have
these literal values. The Gram is derived from adjointness, not supplied. -/
-- Review role: MAIN | OctonionicEvaluationReproduction.no_unit_column_realization
theorem no_unit_column_realization {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : X → H →L[ℝ] Value) (label : Packet → X)
    (hcolumn : ∀ a b : Packet,
      EvaluationKernelReproduction.kernel E (label a) (label b)
          (euclidean OctonionicCubicEndpoint.one) =
        euclidean (OctonionicCubicEndpoint.kernel (probe a) (probe b))) : False := by
  apply no_gram_realization
    (fun a => (E (label a)).adjoint (euclidean OctonionicCubicEndpoint.one))
  intro a b
  rw [unit_section_pairing, hcolumn, unit_pairing]

/-- Full ordered left-multiplication identification on the open ball is
incompatible with actual real Hilbert evaluations. This assumption specifies
the entire value fiber; the proof tests its unit column without an invariant
primitive-line assumption. -/
-- Review role: MAIN | OctonionicEvaluationReproduction.no_evaluation_adjoint_kernel
theorem no_evaluation_adjoint_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : Ball → H →L[ℝ] Value)
    (hkernel : ∀ p q : Ball, ∀ v : Horizontal,
      EvaluationKernelReproduction.kernel E p q (euclidean v) =
        euclidean (octMul (OctonionicCubicEndpoint.kernel p.val q.val) v)) : False := by
  apply no_unit_column_realization E ballProbe
  intro a b
  simpa only [ballProbe, mul_one] using
    hkernel (ballProbe a) (ballProbe b) OctonionicCubicEndpoint.one

end Drk.FPL.OctonionicEvaluationReproduction
