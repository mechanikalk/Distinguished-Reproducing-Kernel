import Lean
import Concise

/-! Compare the actual bottom submodule with the zero singleton. The
    elaborator retrieves historical types alone. All three proofs use
    ordinary equality and the laws of the supplied algebraic structures. -/
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 4000000
set_option linter.all false
namespace Concise.BottomRepair

open Lean Elab Term Meta in
elab "originalType% " n:ident : term => do
  return (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type

universe u_1 u_2 u_3

theorem add : originalType% AddSubmonoid.instBot._proof_1 := by
  intro M inst a b ha hb
  change a = 0 at ha
  change b = 0 at hb
  change a + b = 0
  rw [ha, hb]
  exact add_zero _

theorem scale : originalType% Submodule.instBot._proof_1 := by
  intro R M inst inst' mod c x hx
  change x = 0 at hx
  change c • x = 0
  rw [hx]
  exact smul_zero c

theorem membership : originalType% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_3 := by
  intro R M inst inst' mod x
  rfl

end Concise.BottomRepair
