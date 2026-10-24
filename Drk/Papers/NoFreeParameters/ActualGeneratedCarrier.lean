import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.KernelReturnRigidity
import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection

/-!
Paper extract: the actual constructor output supplies kernel return, its
unitary quadratic, full pair-carrier exhaustion, and dimension selection
from the carried unit anchor and same-generator trace. Retained theorem
statements and proof bodies are unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualGeneratedCarrier

open Matrix KernelJetCarrier CommutatorSelection

variable (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
variable {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
variable (extra : State → Prop) (next : State → State)

/-- Read literal kernel return from the actual constructor output, using the
same canonical kernel carried internally by the input state. -/
-- Review role: BRIDGE | ActualGeneratedCarrier.kernel_return_of_actual_output
theorem kernel_return_of_actual_output {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).action s =
      some (kernel compact (m + 1), t)) (z w : GlobalReturnSelection.Coordinate m) :
    kernel compact (m + 1) ((tangentGenerator u v).mulVec z)
      ((tangentGenerator u v).mulVec w) = kernel compact (m + 1) z w := by
  have hk : GlobalReturnSelection.returnedKernel m u v kernelIn s =
      kernel compact (m + 1) := congrArg Prod.fst (Option.some.inj hout)
  simpa only [GlobalReturnSelection.returnedKernel, hcarry] using
    congrFun (congrFun hk z) w

/-- The actual returned kernel supplies the full Gram identity; it is not a
separate matrix hypothesis. One exact carried event already suffices. -/
-- Review role: BRIDGE | ActualGeneratedCarrier.unitary_of_actual_output
theorem unitary_of_actual_output {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).action s =
      some (kernel compact (m + 1), t)) :
    (tangentGenerator u v).conjTranspose * tangentGenerator u v = 1 :=
  KernelReturnRigidity.unitary_of_kernel_return compact (m + 1) (by omega)
    (tangentGenerator u v)
    (kernel_return_of_actual_output compact m u v kernelIn extra next hcarry hout)

/-- The SAME actual finite Q-event yields its quadratic from skewness and
the Gram identity computed from its returned kernel. -/
-- Review role: BRIDGE | ActualGeneratedCarrier.quadratic_of_actual_output
theorem quadratic_of_actual_output {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).action s =
      some (kernel compact (m + 1), t)) :
    tangentGenerator u v * tangentGenerator u v = (-1 : ℂ) • 1 := by
  have hU := unitary_of_actual_output compact m u v kernelIn extra next hcarry hout
  rw [KernelJetGenerator.tangentGenerator_skew, neg_mul] at hU
  simpa using congrArg Neg.neg hU

/-- Exact carrier exhaustion BEFORE a dimension calculation: every vector is
the image of the inverse pair block, and that image lies in the generated pair
span. The intrinsic trace correction is retained until nonsingularity has been
derived; normalization and orthogonality are not additional inputs. -/
-- Review role: MAIN | ActualGeneratedCarrier.pair_span_eq_top_of_actual_output
theorem pair_span_eq_top_of_actual_output {s t : State}
    (hcarry : kernelIn s = kernel compact (m + 1))
    (hout : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).action s =
      some (kernel compact (m + 1), t)) :
    Submodule.span ℂ (Set.range ![u, v]) = ⊤ := by
  have hd := QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic
    (pairBlock u v) (-1) (by norm_num)
    (quadratic_of_actual_output compact m u v kernelIn extra next hcarry hout)
  apply top_unique
  intro x _
  have hx : (pairBlock u v).mulVec ((pairBlock u v)⁻¹.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  rw [← hx]
  exact pairBlock_image_mem u v _

/-- The carried unit anchor excludes zero. Trace balance of the SAME actual
return excludes one through its derived nonzero quadratic. -/
-- Review role: MAIN | ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
theorem dimension_two_of_admitted_state_of_trace
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) : m = 2 := by
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact QuadraticCommutatorSelection.dimension_eq_two_of_trace_zero
    (QuadraticCommutatorSelection.dimension_pos_of_unit_anchor u hu) u v (-1) (by norm_num)
    (quadratic_of_actual_output compact m u v kernelIn extra next (D.carries hp).1 hout) htrace

end Drk.FPL.ActualGeneratedCarrier
