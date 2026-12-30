import AbcLiftShare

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

variable {A B T Y Z : X}

/-- The same product p = ab and sum c advance the observed sum of
    powers by two steps. -/
theorem abc_lift_step (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (prod : am_mul Q e o a b p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : IntrinsicSum Q x y z) (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v)
    (uv : IntrinsicSum Q u v s) (au : am_mul Q e o a u A) (bv : am_mul Q e o b v B)
    (AB : IntrinsicSum Q A B t) (pz : am_mul Q e o p z g) (cs : am_mul Q e o c s h) :
    IntrinsicSum Q t g h := by
  have hc := count_add w ha hb ab
  have hu := count_mul w ha hx ax
  have hv := count_mul w hb hy by'
  obtain ⟨i,_,bu⟩ := cd_mul w hb hu
  obtain ⟨j,_,av⟩ := cd_mul w ha hv
  obtain ⟨k,_,cu⟩ := cd_mul w hc hu
  obtain ⟨l,_,cv⟩ := cd_mul w hc hv
  have px := am_compose w (aq_comm w prod (cd_axis w hb)) ax bu
  have py := am_compose w prod by' av
  exact raq_medial w (ad_right w (an_group w) ab au bu cu)
    (ad_right w (an_group w) (an_swap w ab) bv av cv) AB (ag_distrib w xy px py pz)
    (ag_distrib w uv cu cv cs)

/-- Use T + p = c² to express the negative contribution using counts.
    The same proof advances both the even sum and the odd quotient. -/
theorem abc_lift_shift (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hx : rc_count Q e o x) (hT : rc_count Q e o T)
    (pT : IntrinsicSum Q p T h)
    (py : am_mul Q e o p y u) (xu : IntrinsicSum Q x u z)
    (yY : CongruentCount Q e o h y Y) (zZ : CongruentCount Q e o h z Z)
    (TY : am_mul Q e o T Y v) (Zv : IntrinsicSum Q Z v t) :
    CongruentCount Q e o h x t := by
  have hy := (residue_counts w hh yY).1
  obtain ⟨i,_,Ty⟩ := cd_mul w hT hy
  obtain ⟨j,_,hj⟩ := cd_mul w hh hy
  obtain ⟨g,zi⟩ := (an_group w).reversible.toProbeSum.total z i
  have xj := az_rotate w xu (ad_right w (an_group w) pT py Ty hj) zi
  have iv := residue_mul_right w hh nh yY hT
    (aq_comm w Ty (cd_axis w hy)) (aq_comm w TY (cd_axis w (residue_counts w hh yY).2))
  exact residue_trans w hh (residue_add_multiple w hx hh nh hy hj xj)
    (residue_add w hh nh zZ iv zi Zv)

#print axioms abc_lift_step
#print axioms abc_lift_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
