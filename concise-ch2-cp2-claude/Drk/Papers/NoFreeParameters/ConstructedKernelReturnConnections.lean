import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelReturn
import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.OctonionicScalarJetTransport
import Drk.Papers.NoFreeParameters.QuaternionicPairKernelReturn

/-!
Connect the field-neutral carried-kernel calculation to the existing CHn
constructor and the specified H/O kernels. The CHn action is definitionally
the same constructor, not a new model of exact return. The full quaternionic
pair action derives its scalar quadratic and dimension bound from this actual
output, for either of the existing compact/inverse kernels.

The O endpoint uses the full eight-real-dimensional coefficient kernel and
the same state-dependent right-pure generator at both arguments. Its branch
exclusion no longer asks separately for kernel invariance, a nonzero primitive
response, a preserved scalar line, or a limiting symmetry. No claim is made
that every octonionic candidate uses this kernel and action.
-/

noncomputable section
namespace Drk.FPL.ConstructedKernelReturnConnections

open Drk.DRK

/-- The CHn construction already used exactly this scalar-neutral rule. The
only new freedom is that the generic rule also allows a state-dependent return. -/
-- Review role: BRIDGE | ConstructedKernelReturnConnections.chn_is_carried_return
theorem chn_is_carried_return (compact : Bool) (m : ℕ)
    (u v : GlobalReturnSelection.Coordinate m) {State : Type*}
    (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (hK : (KernelJetCarrier.kernel compact (m + 1) : GlobalReturnSelection.Kernel m) ≠ 0) :
    GlobalReturnSelection.proposal compact m u v kernelIn extra next =
      CarriedKernelReturn.proposal (KernelJetCarrier.kernel compact (m + 1)) hK
        kernelIn extra (fun _ => (CommutatorSelection.tangentGenerator u v).mulVec) next := rfl

section Quaternionic
open Quaternion
variable {ι : Type*} [Fintype ι]

/-- Both already tested quaternionic kernels, with their original order. -/
-- Review role: SUPPORT | ConstructedKernelReturnConnections.quaternionicKernel
def quaternionicKernel (compact : Bool) : (ι → ℍ) → (ι → ℍ) → ℍ :=
  if compact then QuaternionicCoordinateRestriction.compactKernel
  else QuaternionicCoordinateRestriction.inverseKernel

-- Review role: SUPPORT | ConstructedKernelReturnConnections.quaternionic_kernel_nonzero
theorem quaternionic_kernel_nonzero (compact : Bool) :
    (quaternionicKernel compact : (ι → ℍ) → (ι → ℍ) → ℍ) ≠ 0 := by
  intro h
  have he := congrFun (congrFun h 0) 0
  cases compact <;> norm_num [quaternionicKernel,
    QuaternionicCoordinateRestriction.compactKernel,
    QuaternionicCoordinateRestriction.inverseKernel] at he

/-- The whole-state action uses its internally carried kernel and its own
calculated full quaternionic pair tangent. The defining pair can evolve. -/
-- Review role: BRIDGE | ConstructedKernelReturnConnections.quaternionicProposal
def quaternionicProposal (compact : Bool) {State : Type*}
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (u v : State → ι → ℍ) (next : State → State) :=
  CarriedKernelReturn.proposal (quaternionicKernel compact)
    (quaternionic_kernel_nonzero compact) kernelIn extra
    (fun s => QuaternionicPairKernelReturn.generator (u s) (v s)) next

/-- The scalar quadratic belongs to the SAME actual return at each admitted
event. It is derived from carriage and reproduction; neither it nor norm
preservation nor a nonzero primitive line is an extra premise. -/
-- Review role: MAIN | ConstructedKernelReturnConnections.quaternionic_quadratic_of_transition
theorem quaternionic_quadratic_of_transition (compact : Bool) {State : Type*}
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (u v : State → ι → ℍ) (next : State → State)
    (D : (quaternionicProposal compact kernelIn extra u v next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) (x : ι → ℍ) :
    QuaternionicPairKernelReturn.generator (u s) (v s)
      (QuaternionicPairKernelReturn.generator (u s) (v s) x) = (-1 : ℝ) • x := by
  have hreturn := CarriedKernelReturn.exact_return_of_transition
    (quaternionicKernel compact) (quaternionic_kernel_nonzero compact)
    kernelIn extra (fun s => QuaternionicPairKernelReturn.generator (u s) (v s)) next D h
  cases compact
  · exact QuaternionicPairKernelReturn.quadratic_of_inverse_kernel_return (u s) (v s) hreturn x
  · exact QuaternionicPairKernelReturn.quadratic_of_compact_kernel_return (u s) (v s) hreturn x

/-- The full quaternionic tangent dimension is at most two for any branch of
this calculated action. This does not exclude the surviving H^2 pair. -/
-- Review role: MAIN | ConstructedKernelReturnConnections.quaternionic_dimension_le_two_of_branch
theorem quaternionic_dimension_le_two_of_branch (compact : Bool) {State : Type*}
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (u v : State → ι → ℍ) (next : State → State)
    (D : (quaternionicProposal compact kernelIn extra u v next).AdmittedDomain)
    (B : D.ReproductiveBranch) : Fintype.card ι ≤ 2 := by
  classical
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact QuaternionicPairReturn.dimension_le_two (u s) (v s) (-1) (by norm_num)
    (quaternionic_quadratic_of_transition compact kernelIn extra u v next D ht)

-- Review role: MAIN | ConstructedKernelReturnConnections.quaternionic_higher_dimension_no_branch
theorem quaternionic_higher_dimension_no_branch (compact : Bool) {State : Type*}
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (u v : State → ι → ℍ) (next : State → State)
    (D : (quaternionicProposal compact kernelIn extra u v next).AdmittedDomain)
    (hdim : 2 < Fintype.card ι) : ¬ D.ReproductiveBranch := by
  intro B
  have hle := quaternionic_dimension_le_two_of_branch compact kernelIn extra u v next D B
  omega

end Quaternionic

open OctonionicBoundaryObstruction

-- Review role: SUPPORT | ConstructedKernelReturnConnections.octonionic_kernel_nonzero
theorem octonionic_kernel_nonzero : OctonionicCubicEndpoint.kernel ≠ 0 := by
  intro h
  have he := congrArg Prod.fst (congrFun (congrFun h 0) 0)
  norm_num [OctonionicCubicEndpoint.kernel_zero_left,
    OctonionicCubicEndpoint.one] at he

/-- Compute the return on the input's internal full-valued endpoint kernel.
The primitive coefficient and all other successor content may change at each
event; neither is frozen into an external parameter. -/
-- Review role: BRIDGE | ConstructedKernelReturnConnections.octonionicProposal
def octonionicProposal {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State) :=
  CarriedKernelReturn.proposal OctonionicCubicEndpoint.kernel octonionic_kernel_nonzero
    kernelIn extra (fun s => OctonionicScalarJetTransport.rightGenerator (z s)) next

/-- The computed O action cannot have even a single admitted transition.
Its actual first output would have to satisfy the already calculated, impossible
literal kernel identity on the interior three-axis test. -/
-- Review role: MAIN | ConstructedKernelReturnConnections.octonionic_no_transition
theorem octonionic_no_transition {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State)
    (D : (octonionicProposal kernelIn extra z next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  apply OctonionicScalarJetTransport.no_exact_right_generator_return (z s)
  intro p q _ _
  exact CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra _ next D h p q

/-- No nonempty reproductive branch for this full-valued O construction.
There is no additional exact-return or nonvanishing premise. -/
-- Review role: MAIN | ConstructedKernelReturnConnections.octonionic_no_branch
theorem octonionic_no_branch {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State)
    (D : (octonionicProposal kernelIn extra z next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact octonionic_no_transition kernelIn extra z next D s t ht

end Drk.FPL.ConstructedKernelReturnConnections
