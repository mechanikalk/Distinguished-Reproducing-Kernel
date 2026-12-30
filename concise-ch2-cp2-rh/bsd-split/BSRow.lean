import BCReturn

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

/-- The rows obtained by returning u + v a for rational u and v. -/
def BSRow (Q : X → X → Prop) (e o a x : X) : Prop :=
  ∃ u v t, ZRational Q e o u ∧ ZRational Q e o v ∧
    am_mul Q e o v a t ∧ IntrinsicSum Q u t x

theorem bs_axis (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (hx : BSRow Q e o a x) : Aligned Q e x := by
  obtain ⟨u,v,t,ru,_,va,ut⟩ := hx
  exact an_sum_axis w (zr_axis w ru) (am_closed w va ra) ut

theorem bs_rat (w : rw_marked Q e o f M D P) (a : X)
    (rx : ZRational Q e o x) : BSRow Q e o a x :=
  ⟨x,o,o,rx,zr_whole w (.inl (rc_null am_refl)),am_zero_left,
    (rc_add_zero w am_refl).mpr am_refl⟩

theorem bs_gen (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    BSRow Q e o a a :=
  ⟨o,e,a,zr_whole w (.inl (rc_null am_refl)),zr_whole w (.inl (count_one w)),
    aq_comm w (am_one_right w ra) am_unit,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1⟩

theorem bs_add (w : rw_marked Q e o f M D P)
    (hx : BSRow Q e o a x) (hy : BSRow Q e o a y)
    (xy : IntrinsicSum Q x y z) : BSRow Q e o a z := by
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  obtain ⟨p,q,l,rp,rq,qa,pl⟩ := hy
  have g := an_group w
  obtain ⟨i,up⟩ := g.reversible.toProbeSum.total u p
  obtain ⟨j,vq⟩ := g.reversible.toProbeSum.total v q
  have rj := zr_add w rv rq vq
  obtain ⟨k,ja,_⟩ := am_total w (zr_axis w rj) a
  have tl := ad_right w g vq va qa ja
  exact ⟨i,j,k,zr_add w ru rp up,rj,ja,raq_medial w ut pl up tl xy⟩

theorem bs_neg (w : rw_marked Q e o f M D P)
    (hx : BSRow Q e o a x) (xy : IntrinsicSum Q x y o) : BSRow Q e o a y := by
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  have g := an_group w
  obtain ⟨p,up⟩ := g.reversible.onto u o
  obtain ⟨q,vq⟩ := g.reversible.onto v o
  have rq := zr_neg w rv vq
  obtain ⟨l,qa,_⟩ := am_total w (zr_axis w rq) a
  have tl := ad_right w g vq va qa am_zero_left
  obtain ⟨z,pl⟩ := g.reversible.toProbeSum.total p l
  have xz := raq_neg_add w up tl ut pl
  exact ⟨p,q,l,zr_neg w ru up,rq,qa,(ag_rows w am_refl am_refl (an_unique w xz xy)).mp pl⟩

/-- A nonzero difference between the two slopes would recover a as a
    quotient of rational differences. Thus both coefficients agree by row. -/
theorem bs_unique (w : rw_marked Q e o f M D P) (na : ¬ ZRational Q e o a)
    (ru : ZRational Q e o u) (rv : ZRational Q e o v)
    (rp : ZRational Q e o p) (rq : ZRational Q e o q)
    (va : am_mul Q e o v a t) (qa : am_mul Q e o q a l)
    (ut : IntrinsicSum Q u t x) (pl : IntrinsicSum Q p l x) :
    SameRow Q u p ∧ SameRow Q v q := by
  have g := an_group w
  obtain ⟨d,qd⟩ := g.reversible.onto q v
  have rd := zr_sub w rv rq qd
  obtain ⟨b,da,_⟩ := am_total w (zr_axis w rd) a
  have lb := ad_right w g qd qa da va
  have ub := az_difference w (an_swap w ut) (an_swap w pl) lb
  rcases hs_row_cases w d o with dz|nd
  · have bz := (am_zero w da).mpr (.inl dz)
    exact ⟨(rc_add_zero w bz).mp ub,am_rev ((rc_add_zero w dz).mp qd)⟩
  exact (na (bp_div w rd (zr_sub w rp ru ub) nd da)).elim

#print axioms BSRow
#print axioms bs_axis
#print axioms bs_rat
#print axioms bs_gen
#print axioms bs_add
#print axioms bs_neg
#print axioms bs_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
