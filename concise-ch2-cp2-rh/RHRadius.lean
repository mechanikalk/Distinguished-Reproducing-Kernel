import RHWhole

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

/-- A centered residue r has magnitude a, with a + b = d and a + c = b.
    The identity d² = 2r² + ac + bd gives a strictly positive gap. -/
theorem square_small (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (ab : IntrinsicSum Q a b d) (ac : IntrinsicSum Q a c b)
    (ra : SameRow Q r a ∨ IntrinsicSum Q a r o)
    (rr : am_mul Q e o r r x) (dd : am_mul Q e o d d y) :
    ∃ u v, IntrinsicSum Q x x u ∧ rc_count Q e o v ∧
      (¬ SameRow Q v o) ∧ IntrinsicSum Q u v y := by
  have g := an_group w
  have axis := am_star_axis w (rc_self w ha)
  have aa : am_mul Q e o a a x := by
    rcases ra with eq|neg
    · exact am_move w rr eq eq am_refl
    obtain ⟨h,sq,_⟩ := am_total w axis a
    obtain ⟨j,ar,_⟩ := am_total w axis r
    have hj := ag_distrib w neg sq ar (am_zero_right w axis)
    have jx := ad_right w g neg ar rr am_zero_left
    exact am_move w sq am_refl am_refl (an_unique w (an_swap w hj) jx)
  have nb : ¬ SameRow Q b o := by
    intro bo
    have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl bo).mp ac)).1
    exact nd (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)
  obtain ⟨m,mulB,_⟩ := am_total w axis b
  obtain ⟨n,mulC,_⟩ := am_total w axis c
  obtain ⟨l,mulD,_⟩ := am_total w axis d
  obtain ⟨k,bd,_⟩ := am_total w (am_star_axis w (rc_self w hb)) d
  obtain ⟨u,xx⟩ := g.reversible.toProbeSum.total x x
  obtain ⟨v,nk⟩ := g.reversible.toProbeSum.total n k
  have xn := ag_distrib w ac aa mulC mulB
  have xm := ag_distrib w ab aa mulB mulD
  have lk := ad_right w g ab mulD bd dd
  have un := an_swap w (az_rotate w (an_swap w xn) xx (an_swap w xm))
  have hn := count_mul w ha hc mulC
  have hk := count_mul w hb hd bd
  refine ⟨u,v,xx,count_add w hn hk nk,?_,az_rotate w un nk lk⟩
  intro vo
  have ko := (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hk)
    ((ag_rows w am_refl am_refl vo).mp nk)).2
  exact ((am_zero w bd).mp ko).elim nb nd

/-- The sum of two counts is at most twice the larger one. Preserve the
    positive gap of that double by adding the distance between the counts. -/
theorem small_sum (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xz : ∃ u v, IntrinsicSum Q x x u ∧ rc_count Q e o v ∧
      (¬ SameRow Q v o) ∧ IntrinsicSum Q u v z)
    (yz : ∃ u v, IntrinsicSum Q y y u ∧ rc_count Q e o v ∧
      (¬ SameRow Q v o) ∧ IntrinsicSum Q u v z)
    (xy : IntrinsicSum Q x y t) :
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ IntrinsicSum Q t v z := by
  have finish {a b d : X} (ab : IntrinsicSum Q a b t) (hd : rc_count Q e o d)
      (ad : IntrinsicSum Q a d b)
      (bz : ∃ u v, IntrinsicSum Q b b u ∧ rc_count Q e o v ∧
        (¬ SameRow Q v o) ∧ IntrinsicSum Q u v z) :
      ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ IntrinsicSum Q t v z := by
    obtain ⟨u,v,bb,hv,nv,uv⟩ := bz
    have td := an_swap w (az_rotate w (an_swap w ad) ab bb)
    obtain ⟨p,dv⟩ := (an_group w).reversible.toProbeSum.total d v
    refine ⟨p,count_add w hd hv dv,?_,az_rotate w td dv uv⟩
    intro po
    exact nv (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl po).mp dv)).2
  obtain ⟨d,hd,xd|yd⟩ := rc_distance w hx hy
  · exact finish xy hd xd yz
  exact finish (an_swap w xy) hd yd xz

#print axioms square_small
#print axioms small_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
