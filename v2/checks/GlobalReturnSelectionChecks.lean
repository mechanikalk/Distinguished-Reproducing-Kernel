import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.IntrinsicTraceBalance

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.GlobalReturnSelection Drk.FPL.CommutatorSelection
open scoped Matrix.Norms.Operator

#print axioms carriage
#print axioms actual_output
#print axioms canonical_kernel_return_of_reproductive_branch
#print axioms unitary_of_reproductive_branch
#print axioms quadratic_of_reproductive_branch
#print axioms exponential_formula_of_reproductive_branch
#print axioms quarter_return_of_reproductive_branch
#print axioms euler_half_return_of_reproductive_branch
#print axioms dimension_le_two_of_reproductive_branch
#print axioms dimension_two_of_reproductive_branch
#print axioms higher_dimension_no_branch
#print axioms ch2_proposal
#print axioms ch2_branch

-- A real surviving branch is supplied by the SAME computed whole-state action.
private theorem two_survives :
    ∃ D : (proposal false 2 ![1, 0]
      (Drk.FPL.CarriedAnchorFrame.companion 1 ![1, 0])
      (Drk.FPL.GlobalReturnSuccessor.State.kernelIn
        (compact := false) (Index := Fin 2))
      Drk.FPL.GlobalReturnSuccessor.ValidFrame
      (Drk.FPL.GlobalReturnSuccessor.step false (Fin 2) 1 ![1, 0])).AdmittedDomain,
      D.ReproductiveBranch := by
  apply ch2_branch
  · norm_num
  · norm_num [Fin.sum_univ_two]

#print axioms two_survives

-- One generic statement covers CH3, CH4 and every higher member. The
-- successor may evolve arbitrarily; it cannot repair this first-component defect.
example (m : ℕ) (hm : 2 < m) {State : Type*} (u v : Coordinate m)
    (kernelIn : State → Kernel m) (extra : State → Prop) (next : State → State)
    (D : (proposal false m u v kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  higher_dimension_no_branch false m u v kernelIn extra next hm D

-- The constructor preserves an independently evolving second component.
-- This is an output-equation regression, not an asserted admitted branch.
example (m : ℕ) (u v : Coordinate m) (s : Kernel m × ℤ) :
    ((proposal false m u v Prod.fst (fun _ => True)
      (fun s => (s.1, s.2 + 1))).successor s).2 = s.2 + 1 := rfl

-- In particular, the whole state has not silently been frozen.
example (m : ℕ) (u v : Coordinate m) (s : Kernel m × ℤ) :
    (proposal false m u v Prod.fst (fun _ => True)
      (fun s => (s.1, s.2 + 1))).successor s ≠ s := by
  intro h
  have he := congrArg Prod.snd h
  change s.2 + 1 = s.2 at he
  omega

-- A zero internal kernel actually gives zero output; K is not hard-coded.
example (m : ℕ) (u v : Coordinate m) (j : ℤ) :
    returnedKernel m u v (Prod.fst : Kernel m × ℤ → Kernel m) (0, j) = 0 := rfl

-- No loss of the trace correction when constructing the return.
example (m : ℕ) (u v : Coordinate m) {State : Type*}
    (kernelIn : State → Kernel m) (s : State) (z w : Coordinate m) :
    returnedKernel m u v kernelIn s z w =
      kernelIn s ((pairBlock u v + (pairBlock u v).trace • 1).mulVec z)
        ((pairBlock u v + (pairBlock u v).trace • 1).mulVec w) := rfl

-- Both canonical signs and arbitrary evolving content use the same derived
-- Euler endpoint. A whole-state cycle is neither supplied nor inferred.
example (compact : Bool) (m : ℕ) (u v : Coordinate m)
    (D : (proposal compact m u v (Prod.fst : Kernel m × ℤ → Kernel m)
      (fun _ => True) (fun s => (s.1, s.2 + 1))).AdmittedDomain)
    (B : D.ReproductiveBranch) :
    NormedSpace.exp (Real.pi • tangentGenerator u v) + 1 = 0 ∧
      ∀ s : Kernel m × ℤ,
        ((proposal compact m u v Prod.fst (fun _ => True)
          (fun s => (s.1, s.2 + 1))).successor s).2 = s.2 + 1 :=
  ⟨euler_half_return_of_reproductive_branch compact m u v Prod.fst
    (fun _ => True) (fun s => (s.1, s.2 + 1)) D B, fun _ => rfl⟩

section Downstream

variable (compact : Bool) (m : ℕ) (u v : Coordinate m) {State : Type*}
    (kernelIn : State → Kernel m) (extra : State → Prop) (next : State → State)
    (D : (proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)

-- The actual quarter event supplies b=1 in every candidate dimension.
-- On a nonempty carrier its nonzero quadratic also excludes a zero return,
-- without a phase-velocity premise or a separately assumed hquad.
example (hm : 0 < m) :
    Drk.FPL.BackwardReturnSelection.twoTerm (tangentGenerator u v) 0 1 =
      tangentGenerator u v ∧ tangentGenerator u v ≠ 0 := by
  refine ⟨by simp [Drk.FPL.BackwardReturnSelection.twoTerm], ?_⟩
  intro hz
  have hquad := quadratic_of_reproductive_branch compact m u v kernelIn extra next D B
  rw [hz, Matrix.zero_mul] at hquad
  have hentry := congrArg (fun M => M (⟨0, hm⟩ : Fin m) ⟨0, hm⟩) hquad
  norm_num at hentry

-- The previously conditional trace endpoint now consumes the DERIVED
-- quadratic from this actual branch after the lower-dimensional exclusions,
-- with no new hquad or trace input.
example (hm : 2 ≤ m) :
    (tangentGenerator u v).trace = 0 ∧ tangentGenerator u v = pairBlock u v := by
  have hd := dimension_two_of_reproductive_branch compact m u v kernelIn extra next D B hm
  subst m
  have hquad : tangentGenerator u v * tangentGenerator u v = (-1 : ℂ) • 1 := by
    simpa using quadratic_of_reproductive_branch compact 2 u v kernelIn extra next D B
  exact ⟨Drk.FPL.IntrinsicTraceBalance.trace_zero_of_quadratic u v (-1) (by norm_num) hquad,
    Drk.FPL.IntrinsicTraceBalance.generator_eq_pairBlock_of_quadratic
      u v (-1) (by norm_num) hquad⟩

-- The same result acts on every calculated first jet. It is not a quadratic
-- assertion on every degree of the full RKHS section representation.
example (w : Coordinate m) :
    Drk.FPL.KernelJetGenerator.generator (tangentGenerator u v)
      (Drk.FPL.KernelJetGenerator.generator (tangentGenerator u v)
        (Drk.FPL.KernelJetCarrier.jet (m + 1) w)) =
      -Drk.FPL.KernelJetCarrier.jet (m + 1) w := by
  rw [Drk.FPL.KernelJetGenerator.generator_intertwines_jet,
    Drk.FPL.KernelJetGenerator.generator_intertwines_jet, Matrix.mulVec_mulVec,
    quadratic_of_reproductive_branch compact m u v kernelIn extra next D B,
    Matrix.neg_mulVec, Matrix.one_mulVec]
  exact (Drk.FPL.KernelJetCarrier.jetMap (m + 1)).map_neg w

end Downstream
