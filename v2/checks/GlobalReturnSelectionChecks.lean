import Drk.Papers.NoFreeParameters.GlobalReturnSelection

noncomputable section
open Drk.FPL.GlobalReturnSelection Drk.FPL.CommutatorSelection

#print axioms carriage
#print axioms actual_output
#print axioms dimension_two_of_reproductive_branch
#print axioms higher_dimension_no_branch
#print axioms ch2_proposal
#print axioms ch2_branch

-- A real surviving branch is supplied by the SAME computed whole-state action.
private theorem two_survives :
    ∃ D : (proposal false 0 ![1, 0]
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
example (m : ℕ) {State : Type*} (u v : Coordinate (m + 1))
    (kernelIn : State → Kernel (m + 1)) (extra : State → Prop) (next : State → State)
    (D : (proposal false (m + 1) u v kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  higher_dimension_no_branch false m extra next u v kernelIn D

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
