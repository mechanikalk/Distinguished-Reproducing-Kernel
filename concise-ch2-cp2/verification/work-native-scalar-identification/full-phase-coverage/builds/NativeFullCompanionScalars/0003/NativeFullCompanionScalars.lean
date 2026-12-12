import Drk.Papers.NoFreeParameters.CarriedAnchorFrame
import NativeFullPhaseCoverage

/-! Recovery inside the full original complex realization, not a construction
of its complex carrier. The whole unit-phase companion family determines the
coordinate scalar operators. This comparison explicitly retains Mathlib. -/
noncomputable section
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

/-- The supplied phase set is exactly the full original complex unit-phase
set. Its carrier is not reconstructed by this comparison theorem. -/
theorem unit_scalar_operator (P : (Point → Point) → Prop)
    (hneg : ∀ f, P f → P (fun x => pointNeg (f x)))
    (hcomp : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hphase : ∀ delta, NativeFullPhaseCoverage.UnitPhase delta → P (companion delta))
    (delta : ℂ) (hdelta : NativeFullPhaseCoverage.UnitPhase delta) : P (scalarAction delta) := by
  have hone : NativeFullPhaseCoverage.UnitPhase 1 := by simp [NativeFullPhaseCoverage.UnitPhase]
  have h := hneg _ (hcomp _ _ (hphase delta hdelta) (hphase 1 hone))
  have he : (fun x => pointNeg (companion delta (companion 1 x))) = scalarAction delta :=
    funext (scalar_from_companions delta)
  exact he ▸ h

/-- Inside the original full realization, inverse closure of the entire
unit-phase companion family contains every coordinate scalar action. This
uses the full phase family, not merely the single phase-one companion. -/
theorem full_scalar_recovery (P : (Point → Point) → Prop)
    (hzero : P (fun _ _ => 0))
    (hneg : ∀ f, P f → P (fun x => pointNeg (f x)))
    (hadd : ∀ f g, P f → P g → P (fun x => pointAdd (f x) (g x)))
    (hcomp : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hinv : ∀ f g, P f → (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → P g)
    (hphase : ∀ delta, NativeFullPhaseCoverage.UnitPhase delta → P (companion delta))
    (a : ℂ) : P (scalarAction a) := by
  apply NativeFullPhaseCoverage.unit_phase_generates_complex
    (fun a => P (scalarAction a)) ?_ ?_ ?_ ?_ ?_ ?_ a
  · exact unit_scalar_operator P hneg hcomp hphase 1 (by simp [NativeFullPhaseCoverage.UnitPhase])
  · intro a ha
    rw [show scalarAction (-a) = (fun x => pointNeg (scalarAction a x)) from funext (scalarAction_neg a)]
    exact hneg _ ha
  · intro a b ha hb
    rw [show scalarAction (a+b) = (fun x => pointAdd (scalarAction a x) (scalarAction b x)) from
      funext (scalarAction_add a b)]
    exact hadd _ _ ha hb
  · intro a b ha hb
    rw [show scalarAction (a*b) = (fun x => scalarAction a (scalarAction b x)) from
      funext (scalarAction_mul a b)]
    exact hcomp _ _ ha hb
  · intro a ha
    by_cases hz : a = 0
    · subst a
      rw [inv_zero,show scalarAction 0 = (fun _ _ => 0) from funext scalarAction_zero]
      exact hzero
    · exact hinv _ _ ha (inverse_right a hz) (inverse_left a hz)
  · exact unit_scalar_operator P hneg hcomp hphase

/-- Finite generation with proved two-sided inverses, on the fixed full
original point carrier. No field law is an input to the final membership. -/
inductive Generated : (Point → Point) → Prop where
  | zero : Generated (fun _ _ => 0)
  | phase (delta : ℂ) (h : NativeFullPhaseCoverage.UnitPhase delta) : Generated (companion delta)
  | neg (f : Point → Point) : Generated f → Generated (fun x => pointNeg (f x))
  | add (f g : Point → Point) : Generated f → Generated g → Generated (fun x => pointAdd (f x) (g x))
  | compose (f g : Point → Point) : Generated f → Generated g → Generated (fun x => f (g x))
  | inverse (f g : Point → Point) : Generated f →
      (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → Generated g

theorem every_scalar_generated (a : ℂ) : Generated (scalarAction a) :=
  full_scalar_recovery Generated Generated.zero Generated.neg Generated.add
    Generated.compose Generated.inverse Generated.phase a

end Concise.NativeFullCompanionScalars
