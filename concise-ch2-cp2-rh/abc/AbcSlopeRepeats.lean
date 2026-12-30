import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n p q r x y z : X}

/-- The remaining factor of one leg after removing its radical. -/
def AbcRepeatLeg (Q : X → X → Prop) (e o a x : X) : Prop :=
  rc_count Q e o x ∧ ∃ t, AbcRadical Q e o a t ∧ am_mul Q e o t x a

theorem abc_repeat_legs (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) :
    ∃ x y z, AbcRepeatLeg Q e o a x ∧ AbcRepeatLeg Q e o b y ∧ AbcRepeatLeg Q e o c z := by
  have leg {d : X} (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
      ∃ j, AbcRepeatLeg Q e o d j := by
    obtain ⟨t,rad⟩ := abc_radical_exists w hd nd
    obtain ⟨j,hj,_,tj,_⟩ := abc_repeat w hd nd rad
    exact ⟨j,hj,t,rad,tj⟩
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,_⟩ := point
  obtain ⟨x,ax⟩ := leg ha na
  obtain ⟨y,by'⟩ := leg hb nb
  obtain ⟨z,cz⟩ := leg hc nc
  exact ⟨x,y,z,ax,by',cz⟩

theorem abc_repeat_leg_dvd (w : rw_marked Q e o f M D P)
    (leg : AbcRepeatLeg Q e o a x) : CountDvd Q e o x a := by
  obtain ⟨hx,t,rad,tx⟩ := leg
  exact ⟨t,rad.1,aq_comm w tx (cd_axis w hx)⟩

/-- Coprimality lets the three radicals multiply to the joint radical.
    Regrouping the very same products gives the remaining factor of n. -/
theorem abc_repeat_legs_mul (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ax : AbcRepeatLeg Q e o a x) (by' : AbcRepeatLeg Q e o b y) (cz : AbcRepeatLeg Q e o c z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q) : am_mul Q e o r q n := by
  obtain ⟨_,A,ra,Ax⟩ := ax
  obtain ⟨_,B,rb,By⟩ := by'
  obtain ⟨_,C,rc,Cz⟩ := cz
  obtain ⟨T,AB,TC⟩ := abc_split_radical w point ra rb rc
  obtain ⟨t,ab,tc⟩ := point.2.2.2.2.2.2.1
  exact aq_quad w (aq_quad w Ax By AB xy ab) Cz TC pz tc

#print axioms AbcRepeatLeg
#print axioms abc_repeat_legs
#print axioms abc_repeat_leg_dvd
#print axioms abc_repeat_legs_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
