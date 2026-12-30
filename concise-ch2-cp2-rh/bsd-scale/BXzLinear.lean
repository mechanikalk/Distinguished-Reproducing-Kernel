import BXzBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i j k p s t u v x y : X}

/-- Compare the two readings at the unit and its double. Removing
    twice the first reading leaves the same nonzero multiple of each
    cubic term. No count or rationality premise on either term is needed. -/
theorem bxz_linear (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (cube : hs_cube Q e o p k)
    (ai : IntrinsicSum Q a i u) (bj : IntrinsicSum Q b j u)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (pi : am_mul Q e o p i s) (pj : am_mul Q e o p j t)
    (xs : IntrinsicSum Q x s v) (yt : IntrinsicSum Q y t v) :
    SameRow Q a b ∧ SameRow Q i j := by
  have grp := an_group w
  have rp := ad_axis w pi
  obtain ⟨d,pd⟩ := grp.reversible.onto p k
  have rd := az_diff_axis w rp (ad_axis w ka) pd
  have nd : ¬ SameRow Q d o := by
    intro same
    obtain ⟨q,pp,pq⟩ := cube
    have qe := (am_cancel w (ri_two_live w two) pq (am_one_right w rp)).mpr
      (am_rev ((rc_add_zero w same).mp pd))
    have hp := rc_succ (count_one w) two
    have pe := (factor_one w hp hp (am_move w pp am_refl am_refl qe)).1
    exact am_one_live w (rc_injective w two (grp.reversible.toProbeSum.zero (ra_origin w) e).1 pe)
  obtain ⟨_,pa,_⟩ := am_total w rp a
  obtain ⟨_,pb,_⟩ := am_total w rp b
  obtain ⟨_,pu,_⟩ := am_total w rp u
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,db,_⟩ := am_total w rd b
  have left := bp_sum w (an_swap w (ag_distrib w ai pa pi pu)) (an_swap w xs)
    (ad_right w grp pd pa da ka)
  have right := bp_sum w (an_swap w (ag_distrib w bj pb pj pu)) (an_swap w yt)
    (ad_right w grp pd pb db kb)
  have ab := (am_cancel w nd da db).mpr (grp.cancel left right am_refl)
  exact ⟨ab,grp.cancel ((ag_rows w ab am_refl am_refl).mp ai) bj am_refl⟩

#print axioms bxz_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
