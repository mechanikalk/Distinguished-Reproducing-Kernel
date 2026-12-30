import OPSevenCube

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

/-- In the scan through k, the multiples of p contribute one hit each.
    After these hits the remaining tally is the scan through the quotient. -/
theorem op_grid_fact_division (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (fac : OPFact Q e o k a) :
    ∃ j m b n v, CountDivision Q e o p k j m ∧ OPFact Q e o j b ∧
      CountMultiplicity Q e o p b n ∧ IntrinsicSum Q j n v ∧ CountMultiplicity Q e o p a v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have small : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  refine rc_induct (op_row_counts w fac).1 (fun k => ∀ a, OPFact Q e o k a →
    ∃ j m b n v, CountDivision Q e o p k j m ∧ OPFact Q e o j b ∧
      CountMultiplicity Q e o p b n ∧ IntrinsicSum Q j n v ∧ CountMultiplicity Q e o p a v)
    ?_ ?_ a fac
  · intro k ko a whole
    have start : CountMultiplicity Q e o p a o := tally_start (op_fact_zero w whole ko) am_refl
    exact ⟨k,o,a,o,o,⟨rc_null ko,rc_null am_refl,small,o,
      am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev ko) am_refl,
      (rc_add_zero w am_refl).mpr (am_rev ko)⟩,whole,start,(rc_add_zero w am_refl).mpr ko,start⟩
  intro k h hk ih ke a whole
  obtain ⟨u,prev,hu⟩ := op_fact_strip w hk ke whole
  obtain ⟨j,m,b,n,v,⟨hj,hm,⟨d,hd,nd,md⟩,x,pj,xm⟩,short,tn,jn,tv⟩ := ih u prev
  obtain ⟨c,hc,cd⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨l,me⟩ := plus m e
  have xl := (rc_add_step w me xm).mpr ke
  have lc := an_swap w (az_rotate w cd (an_swap w me) (an_swap w md))
  rcases hs_row_cases w c o with co|nc
  · have xp := (ag_rows w am_refl ((rc_add_zero w co).mp lc) am_refl).mp xl
    obtain ⟨i,je⟩ := plus j e
    have hi := rc_succ hj je
    obtain ⟨y,_,py⟩ := cd_mul w hp.1 hi
    have yh := law.single (ag_distrib w je pj (am_one_right w (cd_axis w hp.1)) py) xp
    have pi := am_move w py am_refl am_refl yh
    obtain ⟨g,_,ib⟩ := cd_mul w hi (op_row_counts w short).2
    obtain ⟨t,tt⟩ := tally_exists w (hit_weight w p) hi (roc_live w hj je)
    obtain ⟨r,et⟩ := plus e t
    obtain ⟨s,nt⟩ := plus n t
    obtain ⟨z,vr⟩ := plus v r
    have th : CountMultiplicity Q e o p h r :=
      tally_push w hp (.inl ⟨am_refl,am_refl⟩) tt pi (an_swap w et)
    exact ⟨i,o,g,s,z,⟨hi,rc_null am_refl,small,h,pi,(zero h).2⟩,op_fact_step w short je ib,
      tally_product w tt tn ib (an_swap w nt),raq_medial w jn et je nt vr,
      tally_product w th tv hu (an_swap w vr)⟩
  have hl := rc_succ hm me
  have lp : Smaller Q e o l p := ⟨c,hc,nc,lc⟩
  have miss : ¬ CountDvd Q e o p h := fun ph =>
    fixed_small_nonmultiple w hp.1 hp.2.1 hl (roc_live w hm me) lp
      (cd_diff w hp.1 hl ⟨j,hj,pj⟩ ph xl)
  obtain ⟨t,tt⟩ := tally_exists w (hit_weight w p) (rc_succ hk ke) (roc_live w hk ke)
  have to' := (hs_row_cases w t o).resolve_right (fun nt => miss ((multiplicity_support w hp tt).mpr nt))
  exact ⟨j,l,b,n,v,⟨hj,hl,lp,x,pj,xl⟩,short,tn,jn,
    tally_product w tt tv hu (an_swap w ((rc_add_zero w to').mpr am_refl))⟩

#print axioms op_grid_fact_division
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
