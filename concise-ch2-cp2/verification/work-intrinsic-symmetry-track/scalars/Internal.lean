namespace Concise.Front
universe u_1

theorem unitsPowerZero : oldType% Units.instMonoid._proof_3 := by
  intro A m a
  exact Units.ext (pow_zero (a:A))

theorem unitsPowerSuccessor : oldType% Units.instMonoid._proof_5 := by
  intro A m n a
  exact Units.ext (pow_succ (a:A) n)

open Lean Elab Term in
elab "hiddenType% " s:str : term => do
  let n := if s.getString == "Real.definition._proof_1._@.Mathlib.Data.Real.Basic.1175651576._hygCtx._hyg.8" then
      Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum `Real.definition._proof_1.«_@».Mathlib.Data.Real.Basic 1175651576) "_hygCtx") "_hyg") 8
    else s.getString.toName
  unless n.toString == s.getString do throwError "Unexpected internal name"
  return (← getConstInfo n).type

theorem bitwiseDecrease : hiddenType% "_private.Init.Data.Nat.Bitwise.Basic.0.Nat.bitwise._unary._proof_1" := by
  intro n m h
  change n/2<n
  apply belowQuot _ (Nat.succ_pos _)
  rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h)

end Concise.Front
