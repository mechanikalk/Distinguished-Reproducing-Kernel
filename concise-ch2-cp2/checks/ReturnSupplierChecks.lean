import Drk.Papers.NoFreeParameters.ReturnSupplierBridge

open Drk.DRK Drk.FPL Drk.DRK.ReturnInvariant

section
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

-- Even an endpoint with b = 0 requires no new mixed-return witness: the
-- previously established nonzero quadratic supplies a mixed point itself.
example {Q : H →L[ℂ] H} {u : H}
    (h : ConjunctiveReturn.ScalarConclusions Q u 1 0) :
    ∃ c : ℝ, c ≠ 0 ∧ KernelTransport.ReturnsKernel (twoTerm Q 0 c) := by
  obtain ⟨ω, _, _, hc, hreturn⟩ := ReturnSupplierBridge.quarter_return_of_scalar_conclusions h
  exact ⟨ω⁻¹, hc, hreturn⟩

-- Original scalar conclusions provide the Gram input of the earlier datum
-- endpoint without imposing state = next or a Hilbert structure on State.
example {Kernel State : Type*} [Zero Kernel]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (R : KernelRealization P H X)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    {state next : State} {k : Kernel}
    (hout : P.action state = some (k, next))
    (htransition : D.Transition state next) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) :=
  ContrapositiveSelection.exact_return_of_transition P D R _ hout htransition
    (ReturnSupplierBridge.returned_gram_of_scalar_conclusions P D R h hout htransition)

end

#print axioms ReturnSupplierBridge.exact_return_of_scalar_conclusions
#print axioms ReturnSupplierBridge.returned_gram_of_scalar_conclusions
#print axioms ReturnSupplierBridge.quarter_return_of_scalar_conclusions
#print axioms ReturnSupplierBridge.generated_flow_eq
