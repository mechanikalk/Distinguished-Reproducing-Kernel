import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation

noncomputable section
open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.SuccessiveReturnEvaluation
  Drk.FPL.CarriedAnchorFrame Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport

#print axioms actual_successor_frame
#print axioms actual_two_return_matrix
#print axioms actual_two_full_carrier
#print axioms actual_two_kernel_formula
#print axioms actual_two_successors
#print axioms actual_two_content
#print axioms actual_four_successors

-- The same formulas hold on both compact and noncompact kernel branches.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s)
    (i : Index) (z : Vec) :
    (((proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor s)).content i : Section) z =
      (s.content i : Section) (-z) :=
  actual_two_content compact Index δ ν hs i z

-- The full state has not returned after two evaluations: its carried direction
-- is nonzero and antipodal. Exact kernel return does not freeze that state.
example (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) :
    (proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor s) ≠ s := by
  intro h
  rw [actual_two_successors compact Index δ ν hs] at h
  have hv : -s.direction = s.direction := congrArg State.direction h
  apply carried_direction_nonzero compact Index hs.2.1
  ext i
  change s.direction i = 0
  have hi := congrFun hv i
  change -s.direction i = s.direction i at hi
  linear_combination -hi / 2
