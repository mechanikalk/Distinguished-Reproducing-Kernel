namespace Concise.Front
universe u_1

theorem integerUnitZero : oldType% Units.instDivInvMonoid._proof_4 := by
  intro A m a
  exact pow_zero a

theorem integerUnitStep : oldType% Units.instDivInvMonoid._proof_5 := by
  intro A m n a
  exact pow_succ a n

theorem integerUnitReverse : oldType% Units.instDivInvMonoid._proof_6 := by
  intro A m n a
  rfl

theorem cancelUnit : oldType% Units.instGroup._proof_1 := by
  intro A m a
  exact Units.ext a.inv_val

end Concise.Front
