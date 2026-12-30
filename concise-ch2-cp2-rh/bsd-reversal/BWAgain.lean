import BWChord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- A fresh chord on the companion returns the squared slope in
    the original distance units. There is no contact test here. -/
def BWAgain (Q : X → X → Prop) (e o d j A J V B z : X) : Prop :=
  ∃ Z Y v T U r, BWChord Q e o A J V B Z Y v T U ∧
    IntrinsicSum Q z d r ∧ am_mul Q e o j r T

theorem bw_again (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (nn : am_mul Q e o n n j) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (left : BZDual Q e o A J V B) (nv : ¬ SameRow Q V o) :
    ∃ z, BWAgain Q e o d j A J V B z := by
  have grp := an_group w
  have av := zr_axis w left.1
  obtain ⟨Z,vz⟩ := by_div w av nv F
  obtain ⟨v,mv⟩ := ap_divide w av (zr_axis w left.2.1) nv
  obtain ⟨Y,mz,_⟩ := am_total w (ad_axis w mv) Z
  obtain ⟨T,mm,_⟩ := am_total w (ad_axis w mv) v
  obtain ⟨U,yu⟩ := grp.reversible.onto Y B
  have live := ri_two_live w two
  obtain ⟨r,jr⟩ := by_div w (am_closed w nn (ad_axis w nn)) (aq_live w nn live live) T
  obtain ⟨z,dz⟩ := grp.reversible.onto d r
  exact ⟨z,Z,Y,v,T,U,r,bw_complete w two en qd Ad aa he jf hJ nJ left vz mv mz mm yu,an_swap w dz,jr⟩

theorem bw_move (w : rw_marked Q e o f M D P)
    (step : BWAgain Q e o d j A J V B z) (eq : SameRow Q z x) :
    BWAgain Q e o d j A J V B x := by
  obtain ⟨Z,Y,v,T,U,r,chord,zd,jr⟩ := step
  exact ⟨Z,Y,v,T,U,r,chord,(ag_rows w eq am_refl am_refl).mp zd,jr⟩

theorem bw_unique (w : rw_marked Q e o f M D P)
    (pt : BJPoint Q e o c x U) (ny : ¬ SameRow Q U o)
    (first : BJThird Q e o d x U x U z) (second : BJThird Q e o d x U x U y) :
    SameRow Q z y := by
  obtain ⟨_,_,_,xx,lz,aa,hit⟩ := first
  obtain ⟨_,_,_,tt,ly,bb,other⟩ := second
  obtain ⟨m,_,_,all⟩ := bp_slope_contact w pt.1 pt.2.1 ny
  have left := (hit.resolve_left (fun h => h.1 am_refl)).2
  have right := (other.resolve_left (fun h => h.1 am_refl)).2
  have eq := am_trans (am_rev (all _ left)) (all _ right)
  have grp := an_group w
  exact grp.cancel ((ag_rows w (grp.single xx tt) am_refl am_refl).mp lz) ly
    (am_congr w aa bb eq eq)

#print axioms BWAgain
#print axioms bw_again
#print axioms bw_move
#print axioms bw_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
