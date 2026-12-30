import BZProduct
import BZTrace
import BZUnits
import BZDual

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

/-- Read V from the common slope and B from the two ordinates.
    There is no restriction on the distance product or sum. -/
def BZPair (Q : X → X → Prop) (e o n c u V B : X) : Prop :=
  ∃ m x y U W r t, BYChord Q e o n c u x U r m ∧ BYChord Q e o n c u y W t m ∧
    ¬ SameRow Q x y ∧ am_mul Q e o m m V ∧ IntrinsicSum Q W B U

theorem bz_forward (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (pair : BZPair Q e o n c u V B) :
    ¬ SameRow Q V o ∧ BZLift Q e o A J V B := by
  obtain ⟨m,x,y,U,W,r,t,left,right,ne,mm,wb⟩ := pair
  obtain ⟨rx,xr,nr,_,R,_,pt,ur,mr⟩ := id left
  obtain ⟨ry,yt,_,_,S,_,_,ut,mt⟩ := id right
  have rn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hR := zr_mul w hu (zr_add w rx rn xr) ur
  have hS := zr_mul w hu (zr_add w ry rn yt) ut
  have hm := bp_div w hR pt.2.1 (aq_live w ur nu nr) (aq_comm w mr (zr_axis w hR))
  have ru := zr_axis w hu
  obtain ⟨v,uv⟩ := by_div w ru nu V
  have av := zr_axis w (bp_div w hu (zr_mul w hm hm mm) nu uv)
  obtain ⟨T,read,single⟩ := bp_read w kc lc hi hp pn two en rx
  obtain ⟨F,other,_⟩ := bp_read w kc lc hi hp pn two en ry
  have rv := by_slope w kc lc hi hp pn two en cube hu nu un left mm uv read
  have tv := by_slope w kc lc hi hp pn two en cube hu nu un right mm uv other
  have rt := bz_product w kc lc hi hp pn two en nn qj rx ry xr yt ne av read other rv tv
  have nv := aq_live w uv nu (fun vo => (single T read).2.2.2 ((am_zero w rv).mpr (.inr vo)))
  have grp := an_group w
  obtain ⟨s,rs⟩ := grp.reversible.toProbeSum.total r t
  obtain ⟨H,RS⟩ := grp.reversible.toProbeSum.total R S
  obtain ⟨b,sb⟩ := grp.reversible.onto S R
  obtain ⟨a,ma,_⟩ := am_total w (zr_axis w hm) b
  have mb := am_move w ma am_refl am_refl (grp.cancel (ag_distrib w sb mt ma mr) wb am_refl)
  obtain ⟨ul,sq⟩ := bz_units w two en nn qj qq un qd Ad
  obtain ⟨g,uu,_⟩ := am_total w ru u
  obtain ⟨prod,sum⟩ := bz_transfer w nu ul uu (sq g uu) ur ut uv rs RS
  have vl := (bz_trace w kc lc hi hp pn two en nn qj qq rx xr nr av rv rt rs).mp read
  exact ⟨nv,m,R,S,b,H,hm,hR,hS,mm,RS,sum.mp vl,prod.mp rt,sb,mb⟩

#print axioms BZPair
#print axioms bz_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
