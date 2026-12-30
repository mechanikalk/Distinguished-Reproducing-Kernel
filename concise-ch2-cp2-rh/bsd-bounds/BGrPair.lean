import BGrBase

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Two steps from z. The term u is p times the previous entry or
    zero at a missing predecessor. Eliminate y before bounding x. -/
theorem bgr_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (box : Box Q e o a p)
    (hb : rc_count Q e o b) (pb : am_mul Q e o p b m) (pm : am_mul Q e o p m n)
    (small : Box Q e o z b) (prev : Box Q e o u b)
    (pz : am_mul Q e o p z l) (ay : am_mul Q e o a y r) (xl : IntrinsicSum Q x l r)
    (az : am_mul Q e o a z v) (yu : IntrinsicSum Q y u v) : Box Q e o x n := by
  have grp := an_group w
  have rp := cd_axis w hp.1
  have ra := bx_box_axis w box
  obtain ⟨c,hc,cp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nc := fun co => hp.2.2.1 (am_rev ((rc_add_zero w co).mp (an_swap w cp)))
  obtain ⟨d,hd,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨P,_,pp⟩ := cd_mul w hp.1 hp.1
  have dp := ag_distrib w cp pc (am_one_right w rp) pp
  have low := be_mono w hp.1 (be_pos w hc nc) (am_one_right w rp) pc
  obtain ⟨s,aa,_⟩ := am_total w ra a
  obtain ⟨t,pt⟩ := grp.reversible.onto p s
  have cost := be_trace_box w hp.1 (whole_square w (be_integer w box) aa)
    (bk_upper w (bq_box_mul w box box aa pp)) dp (bo_inside w) low pt
  obtain ⟨i,au,_⟩ := am_total w ra u
  obtain ⟨j,av,_⟩ := am_total w ra v
  obtain ⟨k,tz,_⟩ := am_total w (bx_box_axis w cost) z
  obtain ⟨q,xi⟩ := grp.reversible.toProbeSum.total x i
  have lj := az_rotate w (an_swap w xl) xi (ag_distrib w yu ay au av)
  have lk := ad_right w grp pt pz tz (am_compose w aa az av)
  have xk := (ag_rows w am_refl am_refl (grp.cancel lj lk am_refl)).mp xi
  obtain ⟨D,_,db⟩ := cd_mul w hd hb
  exact bq_box_diff w (bq_box_mul w cost small tz db) (bq_box_mul w box prev au pb)
    xk (ad_right w grp dp db pb (am_compose w pp pb pm))

#print axioms bgr_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
