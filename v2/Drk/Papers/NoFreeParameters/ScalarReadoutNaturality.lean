import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry
import Drk.Papers.NoFreeParameters.BoundaryLineConnections
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Construct a real invariant line from a scalar first variation of the same
uniquely specified output. Output covariance follows from specification
transport and uniqueness. Its affine scalar readout law is differentiated
at the fixed origin, and the maintained real inner product supplies a Riesz
normal. A nonzero actual curve derivative proves nonvanishing and rank one.

There is no supplied line, rank, dimension, or derivative-covariance premise.
The chart, scalar readout, its affine transport law, and nonzero scalar curve
response remain construction obligations. The input-line endpoint constructs
a line in the chart's Hilbert space V, so a primitive interpretation there needs
a calculated identification. The produced-line endpoint instead sends that
normal through the actual decoded-output derivative T : V →L[ℝ] W. It proves
T n is nonzero and an actual decoded curve derivative, and constructs the line
in W without identifying V and W or requiring T injective. Its primitive
interpretation requires decode to be the actual primitive readout into W;
an exterior determinant line does not supply that identification. V supplies
the maintained input metric for the Riesz construction. An equivariant chart
centered at zero fixes the complete input at its origin, as proved explicitly
below; this bridge does not bypass full-input stabilization or readout descent.
The derivative of the total exactly returned kernel is zero and cannot provide
the required nonzero scalar witness.
-/

noncomputable section
namespace Drk.FPL.ScalarReadoutNaturality

open Filter Topology
open scoped InnerProductSpace

section Specification

variable {G State Y V : Type*}

/-- Uniqueness identifies the transported actual output before any calculus. -/
-- Review role: BRIDGE | ScalarReadoutNaturality.specified_scalar_covariant
theorem specified_scalar_covariant
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (rho : G → V → V) (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (chart : V → State) (F : V → Y) (hF : ∀ z, R (chart z) (F z))
    (hchart : ∀ g z, chart (rho g z) = stateMap g (chart z))
    (scalar : Y → ℝ) (a b : G → ℝ)
    (hscalar : ∀ g y, scalar (outputMap g y) = a g * scalar y + b g)
    (g : G) (z : V) : scalar (F (rho g z)) = a g * scalar (F z) + b g := by
  have htrans : F (rho g z) = outputMap g (F z) :=
    Drk.DRK.SpecificationSymmetry.relation_output_equivariant R hunique
      (stateMap g) (outputMap g) (hpreserves g) (hF z)
      (by simpa only [hchart] using hF (rho g z))
  rw [htrans, hscalar]

end Specification

section Differential

variable {G State V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Equivariance at a linear chart origin includes complete-input stabilization. -/
-- Review role: SUPPORT | ScalarReadoutNaturality.chart_origin_fixed
theorem chart_origin_fixed
    (rho : G → V ≃L[ℝ] V) (stateMap : G → State → State) (chart : V → State)
    (hchart : ∀ g z, chart (rho g z) = stateMap g (chart z)) (g : G) :
    stateMap g (chart 0) = chart 0 := by
  simpa using (hchart g 0).symm

/-- Differentiate the scalar function identity after actual output identification.
An affine offset disappears; the scalar multiplier is retained. -/
-- Review role: BRIDGE | ScalarReadoutNaturality.derivative_affine_transport
theorem derivative_affine_transport
    (rho : V ≃L[ℝ] V) (f : V → ℝ) (r : V →L[ℝ] ℝ)
    (hr : HasFDerivAt f r 0) (a b : ℝ)
    (hcov : ∀ z, f (rho z) = a * f z + b) (v : V) : r (rho v) = a * r v := by
  have hr' : HasFDerivAt f r (rho 0) := by simpa using hr
  have hleft := hr'.comp 0 rho.hasFDerivAt
  have hright := ((hr.const_mul a).add_const b).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hcov)
  have heq := hleft.unique hright
  exact congrArg (fun T : V →L[ℝ] ℝ => T v) heq

/-- A nonzero scalar derivative along a genuine differentiable curve makes the
full scalar differential nonzero; no nonzero covector is independently supplied. -/
-- Review role: BRIDGE | ScalarReadoutNaturality.derivative_nonzero_of_curve
theorem derivative_nonzero_of_curve
    (f : V → ℝ) (r : V →L[ℝ] ℝ) (hr : HasFDerivAt f r 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt (fun t => f (curve t)) c 0) : r ≠ 0 := by
  have hr' : HasFDerivAt f r (curve 0) := hbase.symm ▸ hr
  have hv : r v = c := (hr'.comp_hasDerivAt 0 hcurve).unique hresponse
  intro hz
  apply hc
  simpa [hz] using hv.symm

end Differential

section Riesz

variable {G V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]

/-- A scalar multiplier may reverse orientation. Its nonzero value preserves
the normal's real line, even when the normal itself is not fixed. -/
-- Review role: BRIDGE | ScalarReadoutNaturality.normal_affine_transport
theorem normal_affine_transport
    (rho : V ≃ₗᵢ[ℝ] V) (r : V →L[ℝ] ℝ) (a : ℝ) (ha : a ≠ 0)
    (hcov : ∀ v, r (rho v) = a * r v) :
    rho (ScalarResponse.normal r) = a⁻¹ • ScalarResponse.normal r := by
  have hnormal : a • rho (ScalarResponse.normal r) = ScalarResponse.normal r := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w, rfl⟩ := rho.surjective v
    rw [real_inner_smul_left, rho.inner_map_map,
      ScalarResponse.normal_represents, ScalarResponse.normal_represents, hcov]
  calc
    rho (ScalarResponse.normal r) = a⁻¹ • (a • rho (ScalarResponse.normal r)) := by
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = a⁻¹ • ScalarResponse.normal r := by rw [hnormal]

/-- The line and its real dimension are constructed from the differential. -/
-- Review role: MAIN | ScalarReadoutNaturality.line_of_affine_scalar_differential
theorem line_of_affine_scalar_differential
    (rho : G → V ≃ₗᵢ[ℝ] V) (r : V →L[ℝ] ℝ) (hr : r ≠ 0)
    (a : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hcov : ∀ g v, r (rho g v) = a g * r v) :
    Module.finrank ℝ (ScalarResponse.absorber r) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (rho g).toLinearEquiv)
        (ScalarResponse.absorber r) := by
  refine ⟨ScalarResponse.absorber_rank_one r hr, ?_⟩
  intro g x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change rho g (c • ScalarResponse.normal r) ∈ ScalarResponse.absorber r
  rw [map_smul, normal_affine_transport (rho g) r (a g) (ha g) (hcov g)]
  exact (ScalarResponse.absorber r).smul_mem c
    ((ScalarResponse.absorber r).smul_mem (a g)⁻¹
      (Submodule.mem_span_singleton_self (ScalarResponse.normal r)))

end Riesz

section ActualReadout

variable {G State Y V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]

/-- A same-specification scalar readout supplies derivative covariance,
nonvanishing, and the invariant real line, without an input line or rank bound.
The named chart and readout must be calculated for the actual primitive layer. -/
-- Review role: MAIN | ScalarReadoutNaturality.line_of_specified_scalar_curve
theorem line_of_specified_scalar_curve
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (rho : G → V ≃ₗᵢ[ℝ] V)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (chart : V → State) (F : V → Y) (hF : ∀ z, R (chart z) (F z))
    (hchart : ∀ g z, chart (rho g z) = stateMap g (chart z))
    (scalar : Y → ℝ) (a b : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g y, scalar (outputMap g y) = a g * scalar y + b g)
    (r : V →L[ℝ] ℝ) (hr : HasFDerivAt (fun z => scalar (F z)) r 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt (fun t => scalar (F (curve t))) c 0) :
    Module.finrank ℝ (ScalarResponse.absorber r) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (rho g).toLinearEquiv)
        (ScalarResponse.absorber r) := by
  apply line_of_affine_scalar_differential rho r
    (derivative_nonzero_of_curve (fun z => scalar (F z)) r hr curve v
      hbase hcurve c hc hresponse) a ha
  intro g w
  apply derivative_affine_transport (rho g).toContinuousLinearEquiv
    (fun z => scalar (F z)) r hr (a g) (b g) _ w
  intro z
  exact specified_scalar_covariant R hunique (fun g => rho g) stateMap outputMap
    hpreserves chart F hF hchart scalar a b hscalar g z

end ActualReadout
section OutputDifferential

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiate the covariance of the actual decoded output. Input and
output spaces, and their actions, can be different. -/
-- Review role: BRIDGE | ScalarReadoutNaturality.output_derivative_transport
theorem output_derivative_transport
    (rho : V ≃L[ℝ] V) (tau : W ≃L[ℝ] W) (G : V → W) (T : V →L[ℝ] W)
    (hT : HasFDerivAt G T 0) (hcov : ∀ z, G (rho z) = tau (G z)) (v : V) :
    T (rho v) = tau (T v) := by
  have hT' : HasFDerivAt G T (rho 0) := by simpa using hT
  have hleft := hT'.comp 0 rho.hasFDerivAt
  have hright := (tau.hasFDerivAt.comp 0 hT).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hcov)
  exact congrArg (fun S : V →L[ℝ] W => S v) (hleft.unique hright)

end OutputDifferential

section ProducedLine

variable {G V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Send the scalar differential's Riesz normal through the ACTUAL decoded
output derivative. The result lies in the produced carrier W, not the input V. -/
-- Review role: SUPPORT | ScalarReadoutNaturality.outputNormal
def outputNormal (T : V →L[ℝ] W) (scalar : W →L[ℝ] ℝ) : W :=
  T (ScalarResponse.normal (scalar.comp T))

-- Review role: SUPPORT | ScalarReadoutNaturality.outputLine
def outputLine (T : V →L[ℝ] W) (scalar : W →L[ℝ] ℝ) : Submodule ℝ W :=
  Submodule.span ℝ {outputNormal T scalar}

/-- No injectivity of T is assumed: its scalar witness proves the particular
produced vector nonzero, since scalar(T n) = inner(n,n). -/
-- Review role: MAIN | ScalarReadoutNaturality.output_normal_nonzero
theorem output_normal_nonzero
    (T : V →L[ℝ] W) (scalar : W →L[ℝ] ℝ) (hr : scalar.comp T ≠ 0) :
    outputNormal T scalar ≠ 0 := by
  intro hz
  apply ScalarResponse.normal_ne_zero (scalar.comp T) hr
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [ScalarResponse.normal_represents]
  change scalar (outputNormal T scalar) = 0
  rw [hz, map_zero]

/-- The constructed output vector is an actual derivative along the chart
curve t ↦ t*n. No independent response vector is inserted. -/
-- Review role: MAIN | ScalarReadoutNaturality.output_normal_is_derivative
theorem output_normal_is_derivative
    (G : V → W) (T : V →L[ℝ] W) (hT : HasFDerivAt G T 0)
    (scalar : W →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => G (t • ScalarResponse.normal (scalar.comp T)))
      (outputNormal T scalar) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ => t • ScalarResponse.normal (scalar.comp T))
      (ScalarResponse.normal (scalar.comp T)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ScalarResponse.normal (scalar.comp T))
  have hT' : HasFDerivAt G T ((0 : ℝ) • ScalarResponse.normal (scalar.comp T)) := by
    simpa using hT
  exact hT'.comp_hasDerivAt 0 hcurve

/-- Differential transport constructs an invariant line in the produced space.
The output action need not be isometric; the Riesz metric is on the input. -/
-- Review role: MAIN | ScalarReadoutNaturality.output_line_of_differential
theorem output_line_of_differential
    (rho : G → V ≃ₗᵢ[ℝ] V) (tau : G → W ≃L[ℝ] W)
    (T : V →L[ℝ] W) (scalar : W →L[ℝ] ℝ) (hr : scalar.comp T ≠ 0)
    (a : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g v, (scalar.comp T) (rho g v) = a g * (scalar.comp T) v)
    (hT : ∀ g v, T (rho g v) = tau g (T v)) :
    Module.finrank ℝ (outputLine T scalar) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (tau g).toLinearEquiv)
        (outputLine T scalar) := by
  refine ⟨finrank_span_singleton (output_normal_nonzero T scalar hr), ?_⟩
  intro g x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change tau g (c • T (ScalarResponse.normal (scalar.comp T))) ∈ outputLine T scalar
  rw [map_smul, ← hT, normal_affine_transport (rho g) (scalar.comp T) (a g) (ha g)
    (hscalar g), map_smul]
  exact (outputLine T scalar).smul_mem c ((outputLine T scalar).smul_mem (a g)⁻¹
    (Submodule.mem_span_singleton_self (outputNormal T scalar)))

end ProducedLine

section SpecifiedProducedLine

variable {G State Y V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same unique specified output supplies an invariant, nonzero actual
produced-response line. No input/output carrier identity, injectivity of the
output derivative, rank bound, or independently supplied line is assumed.
To use the primitive-boundary obstruction, decode must be the actual primitive
readout and the chart/transport laws must be calculated from that construction. -/
-- Review role: MAIN | ScalarReadoutNaturality.output_line_of_specified_scalar_curve
theorem output_line_of_specified_scalar_curve
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (rho : G → V ≃ₗᵢ[ℝ] V) (tau : G → W ≃L[ℝ] W)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    (chart : V → State) (F : V → Y) (hF : ∀ z, R (chart z) (F z))
    (hchart : ∀ g z, chart (rho g z) = stateMap g (chart z))
    (decode : Y → W)
    (hdecode : ∀ g y, decode (outputMap g y) = tau g (decode y))
    (scalar : W →L[ℝ] ℝ) (a b : G → ℝ) (ha : ∀ g, a g ≠ 0)
    (hscalar : ∀ g y, scalar (decode (outputMap g y)) =
      a g * scalar (decode y) + b g)
    (T : V →L[ℝ] W) (hT : HasFDerivAt (fun z => decode (F z)) T 0)
    (curve : ℝ → V) (v : V) (hbase : curve 0 = 0)
    (hcurve : HasDerivAt curve v 0) (c : ℝ) (hc : c ≠ 0)
    (hresponse : HasDerivAt (fun t => scalar (decode (F (curve t)))) c 0) :
    Module.finrank ℝ (outputLine T scalar) = 1 ∧
      BoundaryInvariantLine.Invariant (fun g => (tau g).toLinearEquiv)
        (outputLine T scalar) := by
  have hr : HasFDerivAt (fun z => scalar (decode (F z))) (scalar.comp T) 0 :=
    scalar.hasFDerivAt.comp 0 hT
  have hnonzero := derivative_nonzero_of_curve (fun z => scalar (decode (F z)))
    (scalar.comp T) hr curve v hbase hcurve c hc hresponse
  apply output_line_of_differential rho tau T scalar hnonzero a ha
  · intro g w
    apply derivative_affine_transport (rho g).toContinuousLinearEquiv
      (fun z => scalar (decode (F z))) (scalar.comp T) hr (a g) (b g) _ w
    intro z
    exact specified_scalar_covariant R hunique (fun g => rho g) stateMap outputMap
      hpreserves chart F hF hchart (fun y => scalar (decode y)) a b hscalar g z
  · intro g w
    apply output_derivative_transport (rho g).toContinuousLinearEquiv (tau g)
      (fun z => decode (F z)) T hT _ w
    intro z
    have htrans : F (rho g z) = outputMap g (F z) :=
      Drk.DRK.SpecificationSymmetry.relation_output_equivariant R hunique
        (stateMap g) (outputMap g) (hpreserves g) (hF z)
        (by simpa only [hchart] using hF (rho g z))
    change decode (F (rho g z)) = tau g (decode (F z))
    rw [htrans, hdecode]

end SpecifiedProducedLine
end Drk.FPL.ScalarReadoutNaturality
