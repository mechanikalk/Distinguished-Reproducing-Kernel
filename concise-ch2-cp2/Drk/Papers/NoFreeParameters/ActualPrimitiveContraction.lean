import Drk.Papers.NoFreeParameters.ActualRelativePhaseGenerator
import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout
import Drk.Papers.NoFreeParameters.ActualGeneratorSector

/-!
Contract the actual phase-relative velocity with the calculated horizontal
Levi bracket. The two horizontal real directions are u and i*u, where u is
the entering unit anchor and q its produced anchor. The velocities used here
are derivatives of matrices read from actual phase-varied successors, not
the shared quarter-return matrix. The contraction is calculated as 4*i*q.

Consequently it is nonzero and primitive, and its real metric covector is
four times the contact covector of the same produced-section evaluation.
Both vector and scalar readout descend to the produced boundary point q;
unitaries fixing q preserve them even if the complete input changes.

This supplies actual descent for the implemented complex CH2/CP2 candidate.
The phase variation still uses its carried complex determinant. It is not a
field-neutral supplier for the quaternionic/octonionic exclusion theorem.
The factor four is the unhalved sum over a real horizontal basis, not a new
normalization of the maintained kernel or section.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualPrimitiveContraction

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine ActualSuccessorCovariance
open ActualBoundaryScalarReadout ActualGeneratorSector

variable {compact : Bool} {Index : Type*}

/-- The derivative is taken after evaluating the actual relative return. -/
-- Review role: SUPPORT | ActualPrimitiveContraction.horizontalVelocity
def horizontalVelocity (s : State compact Index) (x : Vec) : Vec :=
  deriv (fun t : ℝ => (ActualRelativePhaseGenerator.comparison s t).mulVec x) 0

/-- The unhalved contraction on the entering horizontal real basis. -/
-- Review role: SUPPORT | ActualPrimitiveContraction.primitiveVector
def primitiveVector (s : State compact Index) : Vec :=
  BoundaryLeviLayer.leviBracket (producedAnchor s) s.direction
    (horizontalVelocity s s.direction) +
  BoundaryLeviLayer.leviBracket (producedAnchor s) (Complex.I • s.direction)
    (horizontalVelocity s (Complex.I • s.direction))

/-- The actual comparison moves the entering horizontal direction by -i. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.velocity_on_input
theorem velocity_on_input {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    horizontalVelocity s s.direction = -Complex.I • s.direction :=
  (ActualRelativePhaseGenerator.comparison_input_derivative hs).deriv

/-- The same actual matrix curve acts complex-linearly on the second basis vector. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.velocity_on_imaginary_input
theorem velocity_on_imaginary_input {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    horizontalVelocity s (Complex.I • s.direction) = s.direction :=
  (ActualRelativePhaseGenerator.comparison_imaginary_input_derivative hs).deriv

private theorem overlap_unit {u : Vec} (hu : ∑ i, Complex.normSq (u i) = 1) :
    overlap u u = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hu
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

private theorem overlap_smul_pair (a b : ℂ) (u v : Vec) :
    overlap (a • u) (b • v) = a * star b * overlap u v := by
  simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, StarMul.star_mul]
  ring

/-- Calculate the primitive response from the same actual relative velocity. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitiveVector_formula
theorem primitiveVector_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveVector s = (4 : ℝ) • (Complex.I • producedAnchor s) := by
  have hu : overlap s.direction (producedAnchor s) = 0 := actual_input_horizontal hs
  have hi : overlap (Complex.I • s.direction) (producedAnchor s) = 0 := by
    simpa [hu] using overlap_smul_pair Complex.I 1 s.direction (producedAnchor s)
  have hn : overlap (-Complex.I • s.direction) (producedAnchor s) = 0 := by
    simpa [hu] using overlap_smul_pair (-Complex.I) 1 s.direction (producedAnchor s)
  have hni : overlap (-Complex.I • s.direction) s.direction = -Complex.I := by
    simpa [overlap_unit hs.2.2] using
      overlap_smul_pair (-Complex.I) 1 s.direction s.direction
  have hui : overlap s.direction (Complex.I • s.direction) = -Complex.I := by
    simpa [overlap_unit hs.2.2] using
      overlap_smul_pair 1 Complex.I s.direction s.direction
  rw [primitiveVector, velocity_on_input hs, velocity_on_imaginary_input hs,
    BoundaryLeviLayer.leviBracket_formula _ _ _ hu hn,
    BoundaryLeviLayer.leviBracket_formula _ _ _ hi hu, hni, hui]
  norm_num
  rw [← add_smul]
  norm_num

/-- The contraction recovers four times the actual produced-anchor derivative. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.primitiveVector_eq_response
theorem primitiveVector_eq_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveVector s = (4 : ℝ) • responseVector s := by
  rw [primitiveVector_formula hs, actual_response_is_vertical hs]

/-- It belongs to the bracket-generated primitive layer, not merely the ambient tangent. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitiveVector_mem
theorem primitiveVector_mem {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveVector s ∈ BoundaryLeviLayer.generatedLayer (producedAnchor s) := by
  rw [← actual_line_eq_levi_layer hs, primitiveVector_eq_response hs]
  exact (responseLine s).smul_mem _ (Submodule.subset_span (by simp))

/-- The primitive contraction is nonzero by the actual admitted response calculation. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitiveVector_nonzero
theorem primitiveVector_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : primitiveVector s ≠ 0 := by
  rw [primitiveVector_eq_response hs]
  exact smul_ne_zero (by norm_num) (response_nonzero_and_rank_one hs).1

/-- The contraction spans the actual primitive layer in this construction. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitive_span_eq_layer
theorem primitive_span_eq_layer {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    Submodule.span ℝ {primitiveVector s} =
      BoundaryLeviLayer.generatedLayer (producedAnchor s) := by
  rw [primitiveVector_eq_response hs,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))]
  exact actual_line_eq_levi_layer hs

/-- A real metric readout of the calculated primitive vector. -/
-- Review role: SUPPORT | ActualPrimitiveContraction.scalarReadout
def scalarReadout (s : State compact Index) (v : Vec) : ℝ :=
  realPairing (primitiveVector s) v

/-- The contraction's real covector is exactly the produced boundary contact form. -/
-- Review role: MAIN | ActualPrimitiveContraction.scalarReadout_formula
theorem scalarReadout_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    scalarReadout s v = 4 * contact (producedAnchor s) v := by
  have hswap : overlap (producedAnchor s) v = star (overlap v (producedAnchor s)) := by
    simp [overlap, mul_comm]
  rw [scalarReadout, realPairing, primitiveVector_formula hs]
  have hscale : overlap ((4 : ℝ) • (Complex.I • producedAnchor s)) v =
      (4 : ℂ) * Complex.I * overlap (producedAnchor s) v := by
    simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    norm_num
    ring
  rw [hscale, hswap]
  simp [contact, Complex.mul_re, Complex.mul_im]

/-- The same generated primitive covector evaluates nontrivially on the actual variation. -/
-- Review role: MAIN | ActualPrimitiveContraction.scalarReadout_response
theorem scalarReadout_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : scalarReadout s (responseVector s) = 4 := by
  rw [scalarReadout_formula hs, (actual_contact_response hs).1, mul_one]

/-- On boundary tangents the readout vanishes precisely on horizontals, so it
is a nonzero readout of the primitive quotient rather than a radial probe. -/
-- Review role: MAIN | ActualPrimitiveContraction.scalarReadout_zero_iff_horizontal
theorem scalarReadout_zero_iff_horizontal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec}
    (hv : SphereTangent (producedAnchor s) v) :
    scalarReadout s v = 0 ↔ Horizontal (producedAnchor s) v := by
  rw [scalarReadout_formula hs, mul_eq_zero]
  simp only [show (4 : ℝ) ≠ 0 by norm_num, false_or]
  exact contact_zero_iff_horizontal hv

/-- Descent forgets the entering anchor, phase register, and all extra content,
while retaining the complex geometry and its actual produced boundary point. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitiveVector_descends
theorem primitiveVector_descends {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hq : producedAnchor s = producedAnchor t) : primitiveVector s = primitiveVector t := by
  rw [primitiveVector_formula hs, primitiveVector_formula ht, hq]

/-- The scalar also depends only on the produced boundary data and tested tangent. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.scalarReadout_descends
theorem scalarReadout_descends {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hq : producedAnchor s = producedAnchor t) : scalarReadout s = scalarReadout t := by
  funext v
  rw [scalarReadout_formula hs, scalarReadout_formula ht, hq]

/-- Complete-state transport gives transport of the actual primitive contraction. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.primitiveVector_transport
theorem primitiveVector_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveVector (transportState compact Index U s) = U.mulVec (primitiveVector s) := by
  rw [primitiveVector_eq_response (transportState_admitted compact Index U hU hs),
    primitiveVector_eq_response hs, responseVector_covariant U hU hs, Matrix.mulVec_smul]

/-- Fixing the produced boundary point suffices even when the complete input moves. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitiveVector_fixed_of_boundary_fixed
theorem primitiveVector_fixed_of_boundary_fixed (U : Matrix (Fin 2) (Fin 2) ℂ)
    {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (hq : U.mulVec (producedAnchor s) = producedAnchor s) :
    U.mulVec (primitiveVector s) = primitiveVector s := by
  rw [primitiveVector_formula hs, Matrix.mulVec_smul, Matrix.mulVec_smul, hq]

/-- Boundary fixedness preserves the primitive line even if the whole input
is moved; no independent invariant-line hypothesis is supplied. -/
-- Review role: MAIN | ActualPrimitiveContraction.primitive_line_preserved
theorem primitive_line_preserved (U : Matrix (Fin 2) (Fin 2) ℂ)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hq : U.mulVec (producedAnchor s) = producedAnchor s) {v : Vec}
    (hv : v ∈ Submodule.span ℝ {primitiveVector s}) :
    U.mulVec v ∈ Submodule.span ℝ {primitiveVector s} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [Matrix.mulVec_smul, primitiveVector_fixed_of_boundary_fixed U hs hq]
  exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩

/-- The real scalar transforms with the same unitary on the boundary tangent. -/
-- Review role: BRIDGE | ActualPrimitiveContraction.scalarReadout_transport
theorem scalarReadout_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    scalarReadout (transportState compact Index U s) (U.mulVec v) = scalarReadout s v := by
  rw [scalarReadout_formula (transportState_admitted compact Index U hU hs),
    scalarReadout_formula hs, producedAnchor_transport U hU hs]
  have hov := KernelSectionTransport.overlap_adjoint U.conjTranspose v
    (U.mulVec (producedAnchor s))
  simp only [conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at hov
  simp only [contact, hov]

/-- The scalar readout is the actual produced-section differential up to its
computed fixed coefficient; no kernel normalization is changed. -/
-- Review role: MAIN | ActualPrimitiveContraction.marker_derivative_from_primitive
theorem marker_derivative_from_primitive {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} {curve : ℝ → Vec}
    (hbase : curve 0 = producedAnchor s) (hcurve : HasDerivAt curve v 0) :
    HasDerivAt (fun t => (kernel compact 3 ((1 / 2 : ℂ) • producedAnchor s)
      ((1 / 2 : ℂ) • curve t)).im)
      ((scalarVelocity compact / 4) * scalarReadout s v) 0 := by
  have h := half_marker_contact_derivative (compact := compact)
    (producedAnchor_normSq hs) hbase hcurve
  convert h using 1
  rw [scalarReadout_formula hs]
  ring

end Drk.FPL.ActualPrimitiveContraction
