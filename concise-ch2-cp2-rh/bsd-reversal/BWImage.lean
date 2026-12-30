import BWChord
import BWTwice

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

def BWImage (Q : X → X → Prop) (e o A J T U : X) : Prop :=
  ∃ V B Z Y m, BWChord Q e o A J V B Z Y m T U

theorem bw_image (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) :
    BWImage Q e o A J T U ↔ BZLift Q e o E F T U := by
  constructor
  · rintro ⟨V,B,Z,Y,m,chord⟩
    obtain ⟨prod,⟨S,sum,te⟩,hm,b,zb,mb⟩ := bw_observe w two en qd Ad aa he jf chord
    obtain ⟨left,right,_,_,_,_,_,mm,_⟩ := chord
    exact ⟨m,V,Z,b,S,hm,left.1,right.1,mm,sum,te,prod,zb,mb⟩
  rintro ⟨m,V,Z,b,S,hm,hv,hz,mm,sum,te,prod,zb,mb⟩
  obtain ⟨B,mv,_⟩ := am_total w (zr_axis w hm) V
  obtain ⟨Y,mz,_⟩ := am_total w (zr_axis w hm) Z
  have nv := (bw_distances w hJ nJ jf hv prod).1
  have first := (bw_partner w two en qd Ad aa he jf prod nv mv mm sum hv (zr_mul w hm hv mv)).mpr te
  exact ⟨V,B,Z,Y,m,bw_complete w two en qd Ad aa he jf hJ nJ first prod mv mz mm
    (ag_distrib w zb mz mb mv)⟩

/-- Exact image of the opposite chord on the original cubic. -/
theorem bw_reverse (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (xr : IntrinsicSum Q x d R) (nr : ¬ SameRow Q R o)
    (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BWImage Q e o A J T U ↔ BJPoint Q e o c x y ∧ BPSquare Q e o R := by
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hq := zr_add w (zr_whole w (.inl (count_one w))) hn en
  have ha := zr_mul w hq hd qd
  have re := zr_neg w (zr_add w ha ha aa) he
  have live := ri_two_live w two
  have nj := aq_live w nn live live
  have both := (bw_image w two en qd Ad aa he jf hJ nJ).trans
    (bz_lift (B:=U) w two re (aq_live w jr nj nr))
  have pt := bw_twice w two en nn jn hd cube qd Ad aa he jf xr jr ky
  have sq := (bn_square w).2 _ _ _ (zr_mul w hn hn nn) nj ⟨n,hn,nn⟩ jr
  exact both.trans ⟨fun h => ⟨pt.mp h.1,sq.mpr h.2⟩,fun h => ⟨pt.mpr h.1,sq.mp h.2⟩⟩

#print axioms BWImage
#print axioms bw_image
#print axioms bw_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
