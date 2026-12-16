import Drk.Papers.DistinguishedReproducingKernel.KernelCarriage

/-!
The field-neutral part of the constructed CHn return: evaluate the SAME
kernel carried by the input state at both returned arguments. The scalar
type, carrier, additional content and next state are arbitrary. The return
may depend on the entire current state.

An admitted transition of this calculated action, rather than an independent
kernel-invariance assumption, supplies exact return. This does not assert
that an opaque `ClosureProposal` has this action.
-/

noncomputable section
namespace Drk.DRK.CarriedKernelReturn

variable {X V State : Type*} [Zero V]

/-- Evaluate the input's internal kernel after its own state-dependent return. -/
-- Review role: SUPPORT | CarriedKernelReturn.returnedKernel
def returnedKernel (kernelIn : State → X → X → V) (R : State → X → X)
    (s : State) : X → X → V := fun x y => kernelIn s (R s x) (R s y)

/-- The existing constructed-return pattern, without choosing a scalar field. -/
-- Review role: BRIDGE | CarriedKernelReturn.proposal
def proposal (K : X → X → V) (hK : K ≠ 0)
    (kernelIn : State → X → X → V) (extra : State → Prop)
    (R : State → X → X) (next : State → State) : ClosureProposal (X → X → V) State where
  kernel := K
  kernel_ne_zero := hK
  properlyCarries := fun k s => kernelIn s = k ∧ extra s
  action := fun s => some (returnedKernel kernelIn R s, next s)

variable (K : X → X → V) (hK : K ≠ 0)
    (kernelIn : State → X → X → V) (extra : State → Prop)
    (R : State → X → X) (next : State → State)

-- Review role: BRIDGE | CarriedKernelReturn.carriage
def carriage : KernelCarriage (proposal K hK kernelIn extra R next) where
  kernelIn := kernelIn
  carried := fun h => h.1

/-- The actual output is calculated from the carried kernel, not replaced by K. -/
-- Review role: BRIDGE | CarriedKernelReturn.actual_output
theorem actual_output (s : State) :
    (proposal K hK kernelIn extra R next).action s =
      some (returnedKernel kernelIn R s, next s) := rfl

/-- Proper carriage and the first component of this actual transition force
literal equality of the same kernel under this state's return. -/
-- Review role: MAIN | CarriedKernelReturn.exact_return_of_transition
theorem exact_return_of_transition
    (D : (proposal K hK kernelIn extra R next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) (x y : X) :
    K (R s x) (R s y) = K x y := by
  have hcarry : kernelIn s = K := (D.carries h.1).1
  have hout : returnedKernel kernelIn R s = K :=
    congrArg Prod.fst (Option.some.inj h.2.1)
  simpa only [returnedKernel, hcarry] using congrFun (congrFun hout x) y

/-- The identity holds at EVERY admitted event of a reproductive branch,
including when the generator changes with the full input state. -/
-- Review role: MAIN | CarriedKernelReturn.exact_return_of_branch
theorem exact_return_of_branch
    (D : (proposal K hK kernelIn extra R next).AdmittedDomain)
    (B : D.ReproductiveBranch) {s : State} (hs : D.admitted s) (x y : X) :
    K (R s x) (R s y) = K x y := by
  obtain ⟨t, ht⟩ := B.continues hs
  exact exact_return_of_transition K hK kernelIn extra R next D ht x y

/-- A pointwise obstruction to this actual returned kernel excludes a branch;
arbitrary evolution of the remaining whole-state content cannot repair it. -/
-- Review role: MAIN | CarriedKernelReturn.no_branch_of_return_obstruction
theorem no_branch_of_return_obstruction
    (D : (proposal K hK kernelIn extra R next).AdmittedDomain)
    (hbad : ∀ s, ¬ ∀ x y, K (R s x) (R s y) = K x y) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  exact hbad s (exact_return_of_branch K hK kernelIn extra R next D B hs)

end Drk.DRK.CarriedKernelReturn
