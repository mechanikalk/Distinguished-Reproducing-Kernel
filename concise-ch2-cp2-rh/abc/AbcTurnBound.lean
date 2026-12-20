import AbcTurnMeasure
import AbcLegHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {I G H : X}

/-- One multiplier for all primitive sums of three count squares. -/
def AbcRightBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ p, rc_count Q e o p → (¬ SameRow Q p o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ i j k m s x y z, AbcPoint Q e o i j k m s → AbcLegs Q e o i j k x y z →
        AbcEstimate Q e o k s p h

/-- One multiplier for all observed squares at the specified turn.
    Both norms and the radical are obtained separately for every view. -/
def AbcTurnBound (Q : X → X → Prop) (e o I : X) : Prop :=
  ∀ p, rc_count Q e o p → (¬ SameRow Q p o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ G H x y z k g r, AbcSquareView Q e o I G H x y →
        AbcTurnReading Q e o G H x y z k g r → AbcEstimate Q e o k r p h

theorem abc_estimate_rows (w : rw_marked Q e o f M D P)
    (kc : SameRow Q k c) (sr : SameRow Q s r)
    (bound : AbcEstimate Q e o k s p h) : AbcEstimate Q e o c r p h := by
  rintro x y z ⟨cx,⟨l,pl,ry⟩,hy⟩
  exact bound x y z ⟨rpow_move w cx (am_rev kc) am_refl am_refl,
    ⟨l,pl,rpow_move w ry (am_rev sr) am_refl am_refl⟩,hy⟩

theorem abc_uniform_right (bound : AbcUniform Q e o) : AbcRightBound Q e o := by
  intro p hp np
  obtain ⟨h,hh,nh,all⟩ := bound p hp np
  exact ⟨h,hh,nh,fun i j k m s _ _ _ point _ x y z => all i j k m s x y z point⟩

theorem abc_right_turn (w : rw_marked Q e o f M D P)
    (turn : Turn Q e o I) (bound : AbcRightBound Q e o) : AbcTurnBound Q e o I := by
  intro p hp np
  obtain ⟨h,hh,nh,all⟩ := bound p hp np
  refine ⟨h,hh,nh,?_⟩
  intro G H x y z k g r view read
  obtain ⟨a,b,c,s,i,j,m,measure,legs,point⟩ := abc_turn_measure w turn view
  obtain ⟨_,bk,_,sr⟩ := abc_turn_unique w measure read
  exact abc_estimate_rows w bk sr (all i j b m s x y a point legs)

/-- The same lift yields a view and an actual reading at any turn.
    Coprimality of the squared legs implies coprimality of the legs. -/
theorem abc_lift_view (w : rw_marked Q e o f M D P) (turn : Turn Q e o I)
    (lift : AbcRightLift Q e o d a b c n r i j k m s) :
    ∃ G H x y z g, AbcSquareView Q e o I G H x y ∧ AbcTurnReading Q e o G H x y z k g s := by
  obtain ⟨_,x,y,z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,legs,out,all,_⟩ := lift
  obtain ⟨t,g,xy,tz,rad⟩ := abc_leg_radical w out legs
  obtain ⟨hx,hy,_,xx,yy,_⟩ := legs
  obtain ⟨_,_,ni,nj,cop,_⟩ := out
  obtain ⟨_,v,G,H,_,_,iy,xv,gauss,_,sq,gz,hk⟩ := all I turn
  have nx := fun xo => ni ((am_zero w xx).mpr (.inl xo))
  have ny := fun yo => nj ((am_zero w yy).mpr (.inl yo))
  have prim : CountCoprime Q e o x y := fun p hp px py =>
    cop p hp (cd_trans w px ⟨x,hx,xx⟩) (cd_trans w py ⟨y,hy,yy⟩)
  exact ⟨G,H,x,y,z,g,⟨gauss,sq,⟨v,iy,xv⟩,hx,hy,nx,ny,prim⟩,gz,hk,⟨t,xy,tz⟩,rad⟩

#print axioms AbcRightBound
#print axioms AbcTurnBound
#print axioms abc_estimate_rows
#print axioms abc_uniform_right
#print axioms abc_right_turn
#print axioms abc_lift_view
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
