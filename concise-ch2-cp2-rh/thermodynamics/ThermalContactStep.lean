import ThermalNearestContact
import ThermalAmplitude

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

/-- After a single retention, the least contact is simultaneously
    the metric determinant, the determinant of the first response and
    the squared amplitude at the old peak. Its partner cell is blank. -/
theorem thermal_contact_step (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop} (old : RadiusPeak Q e o U' x r)
    (next : ∀ z, RetainedRows Q e o K L U' z ↔ V' z) :
    ∃ d m u p, K x x d ∧ RadiusPeak Q e o V' d m ∧ am_mul Q e o d d m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) u ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) u ∧
      (∃ v, Amplitude Q e o K x o v ∧ am_mul Q e o v v u) ∧
      am_mul Q e o d u e ∧ am_mul Q e o u u p ∧ am_mul Q e o m p e ∧
      ro_positive Q e o p ∧ Q d u ∧ L d u o ∧
      NearestContact Q e o V' u p ∧
      (∀ z t, NearestContact Q e o V' z t → SameRow Q z u ∧ SameRow Q t p) ∧
      ∀ y, V' y → (Q y u ↔ SameRow Q y d) := by
  obtain ⟨d,m,_,_,xd,_,_,_,_,dd,_,_,top,_,only,_⟩ := thermal_retained_peak w k' l' old
  have high : RadiusPeak Q e o V' d m :=
    ⟨(next d).mp top.1,top.2.1,fun y i vy yy => top.2.2 y i ((next y).mpr vy) yy⟩
  obtain ⟨d',xd',pd'⟩ := (compact_entries w k').2.2 x
  have pd := ro_pos_transfer w pd' ((compact_entries w k').2.1 x x d' d xd' xd)
  obtain ⟨_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,metric,first,_,du,_⟩ :=
    thermal_reading w k' l' xd
  obtain ⟨p,uu,mp,pp,hit,least,unique,touch⟩ := thermal_nearest_contact w ee high
    (fun y i vy yy => (only y i ((next y).mpr vy) yy).mp) pd dd du
  obtain ⟨⟨v,amp⟩,all⟩ := thermal_amplitude w k' xd
  obtain ⟨_,g,vv,gd⟩ := all v amp
  have gu := (am_cancel w pd.2 (am_reverse w gd) du).mpr am_refl
  exact ⟨d,m,u,p,xd,high,dd,metric,first,⟨v,amp,am_move w vv am_refl am_refl gu⟩,
    du,uu,mp,pp,hit,((thermal_contact_cell w ee k' l').2 d u).1.mpr hit,least,unique,touch⟩

#print axioms thermal_contact_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
