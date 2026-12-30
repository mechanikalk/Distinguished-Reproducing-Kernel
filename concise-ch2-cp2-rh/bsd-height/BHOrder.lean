import BHForm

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

theorem bh_then (w : rw_marked Q e o f M D P)
    (ab : Within Q e o a b) (bc : Smaller Q e o b c) : Smaller Q e o a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,ny,by'⟩ := bc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact ⟨z,count_add w hx hy xy,
    (ro_rise w (roc_nonnegative w hx) ⟨roc_nonnegative w hy,ny⟩ xy).2,
    az_rotate w ax xy by'⟩

theorem bh_up (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (bc : Within Q e o b c) : Smaller Q e o a c := by
  obtain ⟨x,hx,nx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact ⟨z,count_add w hx hy xy,
    (ro_rise w (roc_nonnegative w hy) ⟨roc_nonnegative w hx,nx⟩ (an_swap w xy)).2,
    az_rotate w ax xy by'⟩

theorem bh_square_lt (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (lt : Smaller Q e o a b) : Smaller Q e o x y := by
  have grp := an_group w
  obtain ⟨v,hv,nv,av⟩ := lt
  obtain ⟨d,hd,xd|yd⟩ := rc_distance w hx hy
  · refine ⟨d,hd,?_,xd⟩
    intro do'
    have eq := (rc_add_zero w do').mp xd
    have ab := am_congr w xx yy eq eq
    exact nv (grp.cancel av ((grp.reversible.toProbeSum.zero (ra_origin w) a).2) (am_rev ab))
  obtain ⟨s,yx⟩ := grp.reversible.toProbeSum.total y x
  obtain ⟨t,ht,ds⟩ := cd_mul w hd (count_add w hy hx yx)
  have bt := bp_square_gap w yy xx yx yd ds
  have tv := az_difference w av ((grp.reversible.toProbeSum.zero (ra_origin w) b).2) bt
  exact (nv (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w ht) tv).1).elim

/-- A divisor of a live count does not exceed it. -/
theorem bh_divisor (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (nb : ¬ SameRow Q b o)
    (div : CountDvd Q e o a b) : Within Q e o a b := by
  obtain ⟨d,hd,ad⟩ := div
  obtain ⟨u,hu,ud⟩ := (rc_cases hd).resolve_left (fun h => nb ((am_zero w ad).mpr (.inr h)))
  obtain ⟨r,hr,au⟩ := cd_mul w ha hu
  exact ⟨r,hr,an_swap w (ag_distrib w ud au (am_one_right w (cd_axis w ha)) ad)⟩

#print axioms bh_then
#print axioms bh_up
#print axioms bh_square_lt
#print axioms bh_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
