import OPFifthPlusSquare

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

/-- Write x = 2h+1. The square of x²+h is at most x⁴+x³,
    since h² ≤ x². The next square is x⁴+x³+x²+(h+1)²,
    strictly above the five terms. -/
theorem op_fifth_plus_gap {F L C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x) (fx : Within Q e o F x)
    (xx : am_mul Q e o x x a) (xa : am_mul Q e o x a b) (xb : am_mul Q e o x b c)
    (ac : IntrinsicSum Q a c i) (ci : IntrinsicSum Q b i j)
    (ij : IntrinsicSum Q x j L) (je : IntrinsicSum Q L e C) :
    ¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y C := by
  rintro ⟨y,hy,yy⟩
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ed : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨h,r,hh,dh,rx⟩ := (count_class_quotient w hd (roc_live w one two) one ed).mp
    (op_odd w two hx odd)
  have ha := count_mul w hx hx xx
  have aa := am_compose w xx xa xb
  have ax := aq_comm w xa (cd_axis w ha)
  obtain ⟨n,xe⟩ := plus x e
  obtain ⟨p,_,an⟩ := cd_mul w ha (rc_succ hx xe)
  have ba := ag_distrib w xe ax (am_one_right w (cd_axis w ha)) an
  have cp := az_rotate w (an_swap w ac) (an_swap w ba) (an_swap w ci)
  have jn := az_rotate w (an_swap w ij) xe je
  obtain ⟨u,ah⟩ := plus a h
  have hu := count_add w ha hh ah
  rcases op_bound w hy hu with yu|uy
  · obtain ⟨v,_,uu⟩ := cd_mul w hu hu
    obtain ⟨m,_,sq⟩ := cd_mul w hh hh
    obtain ⟨z,_,ar⟩ := cd_mul w ha (count_mul w hd hh dh)
    obtain ⟨k,zm⟩ := plus z m
    have dbl := (ri_double w two).mp dh
    have ck := op_fifth_plus_square w ha hh ah dbl aa sq ar zm uu
    have hx' := within_trans w (show Within Q e o h r from ⟨h,hh,dbl⟩) ⟨e,one,rx⟩
    have za := ag_distrib w rx ar (am_one_right w (cd_axis w ha)) ax
    have kb := (op_shift w zm za).mpr (op_mul_limits w hx hh hx' hx' sq xx)
    have vj := (op_shift w ck cp).mpr (within_trans w kb ⟨a,ha,ba⟩)
    exact read_no_back w ⟨n,rc_succ hx xe,roc_live w hx xe,jn⟩
      (within_trans w (op_mul_limits w hu hy yu yu yy uu) vj)
  obtain ⟨s,he⟩ := plus h e
  obtain ⟨z,as'⟩ := plus a s
  have hs := rc_succ hh he
  have hz := count_add w ha hs as'
  have zy := op_many_succ w uy (bezout_translate w he ah as')
  obtain ⟨v,_,zz⟩ := cd_mul w hz hz
  obtain ⟨m,_,sq⟩ := cd_mul w hs hs
  obtain ⟨k,pm⟩ := plus p m
  obtain ⟨dbl,high⟩ := op_fifth_plus_high w two three four five fx hh dh rx he xe sq
  have ck := op_fifth_plus_square w ha hs as' dbl aa sq an pm zz
  have jm := an_swap w (az_rotate w (an_swap w pm) (an_swap w cp) (an_swap w ck))
  exact read_no_back w high ((op_shift w jm jn).mp (op_mul_limits w hy hz zy zy zz yy))

#print axioms op_fifth_plus_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
