import ThermalContactStep
import ThermalPeakSpread

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every positive repetition has an actual last evaluation. Extract
    its source from the iteration itself and compare every contact. -/
theorem thermal_retained_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {V' : X → Prop} (nz : ¬ SameRow Q n o)
    (run : RetentionAfter Q e o K L (SameRow Q o) n V') :
    ∃ x d m u p, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o n m ∧
      K x x d ∧ RadiusPeak Q e o V' d m ∧ am_mul Q e o d d m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) u ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) u ∧
      (∃ v, Amplitude Q e o K x o v ∧ am_mul Q e o v v u) ∧
      am_mul Q e o d u e ∧ am_mul Q e o u u p ∧ am_mul Q e o m p e ∧
      ro_positive Q e o p ∧ Q d u ∧ L d u o ∧
      NearestContact Q e o V' u p ∧
      (∀ z t, NearestContact Q e o V' z t → SameRow Q z u ∧ SameRow Q t p) ∧
      ∀ y, V' y → (Q y u ↔ SameRow Q y d) := by
  rcases thermal_retention_cases run with base|⟨i,U',prev,_,next⟩
  · exact False.elim (nz base.1)
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  obtain ⟨_,x,_,_,old,_⟩ := thermal_retention_growth w k' l' initial prev
  obtain ⟨d,m,u,p,xd,top,rest⟩ := thermal_contact_step w ee k' l' old next
  obtain ⟨cm,nm,le⟩ := thermal_retained_count w k' l' nz run top
  exact ⟨x,d,m,u,p,cm,nm,le,xd,top,rest⟩

#print axioms thermal_retained_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
