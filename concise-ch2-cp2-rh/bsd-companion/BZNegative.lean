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
variable {e o f h i k l r z A B J V : X}

/-- Write V = −r and s = V+A. The square gap from s to A gives
    4J−s² = r(s+A)+k. Dividing by r therefore gives a rational
    square, with witness B/r, whose sum with r is 2A+k/r. -/
theorem bz_negative (w : rw_marked Q e o f M D P)
    (hA : ZRational Q e o A) (aa : am_mul Q e o A A z)
    (zz : IntrinsicSum Q z k l) (jj : IntrinsicSum Q J J i)
    (ii : IntrinsicSum Q i i l) (AA : IntrinsicSum Q A A h)
    (dual : BZDual Q e o A J V B) (Vr : IntrinsicSum Q V r o)
    (nr : ¬ SameRow Q r o) :
    ∃ t u v, am_mul Q e o r t k ∧ BPSquare Q e o u ∧
      IntrinsicSum Q u r v ∧ IntrinsicSum Q h t v := by
  obtain ⟨hV,hB,s,d,g,va,⟨y,U,L,ss,JJ,UU,Ld⟩,Vd,BB⟩ := dual
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have plus := grp.reversible.toProbeSum.total
  have Ui := grp.single JJ jj
  have Ll := grp.single ((ag_rows w Ui Ui am_refl).mp UU) ii
  have ld := (ag_rows w Ll am_refl am_refl).mp Ld
  have sr := bp_swap w Vr (zero A).1 va
  have hr := zr_sub w hA (zr_add w hV hA va) sr
  have axis := zr_axis w hr
  obtain ⟨t,rt⟩ := by_div w axis nr k
  obtain ⟨a,sa⟩ := plus s A
  obtain ⟨u,at'⟩ := plus a t
  obtain ⟨v,ht⟩ := plus h t
  have ur := bp_swap w (bp_swap w sr AA sa) ht at'
  obtain ⟨b,ra,_⟩ := am_total w axis a
  obtain ⟨c,ru,_⟩ := am_total w axis u
  have yb := bp_square_gap w ss aa sa sr ra
  have yc := az_rotate w yb (ag_distrib w at' ra rt ru) zz
  have dc := az_difference w ld (zero y).2 yc
  obtain ⟨_,rd,_⟩ := am_total w axis d
  obtain ⟨_,rc,_⟩ := am_total w axis c
  have eq := grp.cancel (ag_distrib w dc rd rc (am_zero_right w axis))
    (an_swap w (ad_right w grp Vr Vd rd am_zero_left)) am_refl
  obtain ⟨_,rr,_⟩ := am_total w axis r
  have prod := am_compose w rr ru (am_move w rc am_refl am_refl eq)
  exact ⟨t,u,v,rt,bp_square_distance w hr hB nr rr prod BB,ur,ht⟩

#print axioms bz_negative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
