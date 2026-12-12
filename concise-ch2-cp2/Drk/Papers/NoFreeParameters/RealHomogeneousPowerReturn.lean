import Drk.Papers.NoFreeParameters.RealHomogeneousPowerObstruction
import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution

/-!
The same carried-kernel convolution construction for every real homogeneous
degree p ≥ 2. The degree and the number of coordinates are independent.
Admission supplies integrability and exact reproduction from its own
predecessor; the power-kernel obstruction then excludes that admission.
Specializing p = n + 1 on n + 1 homogeneous coordinates covers every positive
projective dimension n without fixing the degree to three.
-/

noncomputable section
namespace Drk.FPL.RealHomogeneousPowerReturn

open MeasureTheory Drk.DRK
open RealHomogeneousPowerObstruction

variable {ι Ω State : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

-- Review role: SUPPORT | RealHomogeneousPowerReturn.ambientKernel_ne_zero
theorem ambientKernel_ne_zero (p : ℕ) (i : ι) :
    (ambientKernel p : (ι → ℝ) → (ι → ℝ) → ℝ) ≠ 0 := by
  intro h
  have hi := congrFun (congrFun h (Pi.single i 1)) (Pi.single i 1)
  norm_num [ambientKernel, Pi.single_apply] at hi

/-- The action evaluates the kernel actually carried by the input. Its
remaining state update is unrestricted, as in the cubic construction. -/
-- Review role: BRIDGE | RealHomogeneousPowerReturn.proposal
def proposal (p : ℕ) (i : ι) (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((ι → ℝ) → (ι → ℝ) → ℝ) State :=
  CarriedKernelConvolution.proposal (ambientKernel p) (ambientKernel_ne_zero p i)
    μ label (fun a b => a * b) kernelIn extra next

-- Review role: MAIN | RealHomogeneousPowerReturn.no_transition
theorem no_transition (p : ℕ) (hp : 2 ≤ p) (i j : ι) (hij : i ≠ j)
    (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal p i μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    (ambientKernel p) (ambientKernel_ne_zero p i) μ label (fun a b => a * b)
    kernelIn extra next D h
  apply no_ambient_reproducing_measure p hp μ label i j hij hi
  intro x y
  exact congrFun (congrFun hr x) y

/-- Prior production alone supplies the contradictory transition. -/
-- Review role: MAIN | RealHomogeneousPowerReturn.admitted_empty
theorem admitted_empty (p : ℕ) (hp : 2 ≤ p) (i j : ι) (hij : i ≠ j)
    (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal p i μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨t, ht, hout⟩ := D.prior hs
  exact no_transition p hp i j hij μ label kernelIn extra next D t s ⟨ht, hout, hs⟩

-- Review role: MAIN | RealHomogeneousPowerReturn.no_branch
theorem no_branch (p : ℕ) (hp : 2 ≤ p) (i j : ι) (hij : i ≠ j)
    (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal p i μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro h
  obtain ⟨s, hs⟩ := h.nonempty
  exact admitted_empty p hp i j hij μ label kernelIn extra next D s hs

/-- Degree n + 1 on n + 1 homogeneous coordinates, for every n ≥ 1. -/
-- Review role: MAIN | RealHomogeneousPowerReturn.dimension_degree_admitted_empty
theorem dimension_degree_admitted_empty (n : ℕ) (hn : 1 ≤ n)
    (μ : Measure Ω) (label : Ω → Fin (n + 1) → ℝ)
    (kernelIn : State → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal (n + 1) (0 : Fin (n + 1))
      μ label kernelIn extra next).AdmittedDomain) (s : State) : ¬ D.admitted s := by
  let j : Fin (n + 1) := ⟨1, by omega⟩
  exact admitted_empty (n + 1) (by omega) 0 j (by simp [j])
    μ label kernelIn extra next D s

end Drk.FPL.RealHomogeneousPowerReturn
