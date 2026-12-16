import Drk.Papers.DistinguishedReproducingKernel.KernelCarriage
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
A calculated convolution action on the SAME kernel carried by the input.
The sampling measure, sampling labels and ordered binary combination stay
fixed. Its technical domain consists exactly of integrable kernel products;
outside that domain the action is undefined, rather than using the totalized
Bochner integral as a claimed analytic value.

An actual admitted transition supplies both integrability and exact return.
No multiplication, associativity, scalar field of values, or prescribed
evolution of the remaining whole state is assumed. This is a construction
family, not an identification of every DRK action with convolution.
-/

noncomputable section
namespace Drk.DRK.CarriedKernelConvolution

open MeasureTheory

variable {X Ω V State : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Technical well-posedness of all the actual ordered products. -/
-- Review role: SUPPORT | CarriedKernelConvolution.IntegrableKernel
def IntegrableKernel (μ : Measure Ω) (label : Ω → X) (combine : V → V → V)
    (K : X → X → V) : Prop :=
  ∀ x y, Integrable (fun a => combine (K x (label a)) (K (label a) y)) μ

/-- The same fixed measure and binary operation calculate the returned kernel. -/
-- Review role: SUPPORT | CarriedKernelConvolution.convolution
def convolution (μ : Measure Ω) (label : Ω → X) (combine : V → V → V)
    (K : X → X → V) : X → X → V :=
  fun x y => ∫ a, combine (K x (label a)) (K (label a) y) ∂μ

/-- Integrability is the technical-domain guard, not an admission filter. -/
-- Review role: BRIDGE | CarriedKernelConvolution.proposal
def proposal [CompleteSpace V] (K : X → X → V) (hK : K ≠ 0)
    (μ : Measure Ω) (label : Ω → X) (combine : V → V → V)
    (kernelIn : State → X → X → V) (extra : State → Prop)
    (next : State → State) : ClosureProposal (X → X → V) State := by
  classical
  exact {
    kernel := K
    kernel_ne_zero := hK
    properlyCarries := fun k s => kernelIn s = k ∧ extra s
    action := fun s => if IntegrableKernel μ label combine (kernelIn s)
      then some (convolution μ label combine (kernelIn s), next s) else none }

variable [CompleteSpace V] (K : X → X → V) (hK : K ≠ 0)
    (μ : Measure Ω) (label : Ω → X) (combine : V → V → V)
    (kernelIn : State → X → X → V) (extra : State → Prop)
    (next : State → State)

-- Review role: BRIDGE | CarriedKernelConvolution.carriage
def carriage : KernelCarriage (proposal K hK μ label combine kernelIn extra next) where
  kernelIn := kernelIn
  carried := fun h => h.1

-- Review role: BRIDGE | CarriedKernelConvolution.actual_output
theorem actual_output (s : State)
    (hi : IntegrableKernel μ label combine (kernelIn s)) :
    (proposal K hK μ label combine kernelIn extra next).action s =
      some (convolution μ label combine (kernelIn s), next s) := by
  simp only [proposal, if_pos hi]

-- Review role: BRIDGE | CarriedKernelConvolution.undefined_of_not_integrable
theorem undefined_of_not_integrable (s : State)
    (hi : ¬ IntegrableKernel μ label combine (kernelIn s)) :
    (proposal K hK μ label combine kernelIn extra next).action s = none := by
  simp only [proposal, if_neg hi]

/-- A realized action cannot obtain its value from a nonintegrable product. -/
-- Review role: MAIN | CarriedKernelConvolution.integrable_of_wellDefined
theorem integrable_of_wellDefined (s : State)
    (h : (proposal K hK μ label combine kernelIn extra next).WellDefined s) :
    IntegrableKernel μ label combine (kernelIn s) := by
  classical
  obtain ⟨output, hout⟩ := h
  by_contra hi
  rw [undefined_of_not_integrable K hK μ label combine kernelIn extra next s hi] at hout
  cases hout

/-- Both analytic well-posedness and exact reproduction come from the same
transition. Neither is supplied as an independent integral hypothesis. -/
-- Review role: MAIN | CarriedKernelConvolution.reproduction_of_transition
theorem reproduction_of_transition
    (D : (proposal K hK μ label combine kernelIn extra next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    IntegrableKernel μ label combine K ∧ convolution μ label combine K = K := by
  have hcarry : kernelIn s = K := (D.carries h.1).1
  have hi := integrable_of_wellDefined K hK μ label combine kernelIn extra next s
    (D.wellDefined h.1)
  have hout := actual_output K hK μ label combine kernelIn extra next s hi
  have heq := congrArg Prod.fst (Option.some.inj (hout.symm.trans h.2.1))
  exact ⟨hcarry ▸ hi, hcarry ▸ heq⟩

/-- A nonempty reproductive branch supplies one such actual transition. -/
-- Review role: MAIN | CarriedKernelConvolution.reproduction_of_branch
theorem reproduction_of_branch
    (D : (proposal K hK μ label combine kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) :
    IntegrableKernel μ label combine K ∧ convolution μ label combine K = K := by
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact reproduction_of_transition K hK μ label combine kernelIn extra next D ht

end Drk.DRK.CarriedKernelConvolution
