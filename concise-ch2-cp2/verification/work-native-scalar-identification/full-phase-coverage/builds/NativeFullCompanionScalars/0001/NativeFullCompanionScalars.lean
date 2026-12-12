import Drk.Papers.NoFreeParameters.CarriedAnchorFrame

/-! Recovery inside the full original complex realization, not a construction
of its complex carrier. The whole unit-phase companion family determines the
coordinate scalar operators. This comparison explicitly retains Mathlib. -/
namespace Concise.NativeFullCompanionScalars
abbrev Point := Fin 2 → ℂ
abbrev companion := Drk.FPL.CarriedAnchorFrame.companion

def scalarAction (a : ℂ) (x : Point) : Point := fun j => a*x j
def pointNeg (x : Point) : Point := fun j => -x j
def pointAdd (x y : Point) : Point := fun j => x j+y j

theorem companion_composition (delta epsilon : ℂ) (x : Point) :
    companion delta (companion epsilon x) = scalarAction (-(delta*star epsilon)) x := by
  funext j
  fin_cases j <;> simp [companion,Drk.FPL.CarriedAnchorFrame.companion,scalarAction] <;> ring

theorem scalar_from_companions (delta : ℂ) (x : Point) :
    pointNeg (companion delta (companion 1 x)) = scalarAction delta x := by
  rw [companion_composition]
  funext j
  simp [pointNeg,scalarAction]

theorem scalarAction_zero (x : Point) : scalarAction 0 x = fun _ => 0 := by
  funext j; simp [scalarAction]

theorem scalarAction_one (x : Point) : scalarAction 1 x = x := by
  funext j; simp [scalarAction]

theorem scalarAction_neg (a : ℂ) (x : Point) : scalarAction (-a) x = pointNeg (scalarAction a x) := by
  funext j; simp [scalarAction,pointNeg]

theorem scalarAction_add (a b : ℂ) (x : Point) :
    scalarAction (a+b) x = pointAdd (scalarAction a x) (scalarAction b x) := by
  funext j; simp [scalarAction,pointAdd,add_mul]

theorem scalarAction_mul (a b : ℂ) (x : Point) : scalarAction (a*b) x = scalarAction a (scalarAction b x) := by
  funext j; simp [scalarAction,mul_assoc]

theorem scalarAction_faithful (a b : ℂ) (h : ∀ x, scalarAction a x = scalarAction b x) : a = b := by
  have hh := congrFun (h (fun _ => 1)) 0
  simpa [scalarAction] using hh

theorem inverse_left (a : ℂ) (ha : a ≠ 0) (x : Point) : scalarAction a⁻¹ (scalarAction a x) = x := by
  rw [← scalarAction_mul,inv_mul_cancel₀ ha,scalarAction_one]

theorem inverse_right (a : ℂ) (ha : a ≠ 0) (x : Point) : scalarAction a (scalarAction a⁻¹ x) = x := by
  rw [← scalarAction_mul,mul_inv_cancel₀ ha,scalarAction_one]

end Concise.NativeFullCompanionScalars
