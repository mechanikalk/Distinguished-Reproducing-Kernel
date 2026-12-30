import OPOrbitUnique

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


/-- The signed step reads g+b as a multiple of q. Adding b(g+b)
    to g² gives the same row as adding g(g+b) to b². The resulting
    positive step g² is above one and prime to r. -/
theorem op_orbit_step_square {g' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (rg : rpow_at Q e o r g' b) (rb : IntrinsicSum Q r b c)
    (cd : CongruentCount Q e o q c d) :
    ∃ L s v, IntrinsicSum Q g' g' L ∧ am_mul Q e o g g s ∧ am_mul Q e o b b v ∧
      rpow_at Q e o r L v ∧ CongruentCount Q e o q s v ∧ rc_count Q e o s ∧
      Smaller Q e o e s ∧ (¬ CountDvd Q e o r s) ∧
      ∃ t, am_mul Q e o r r t ∧ Within Q e o s t := by
  have one := count_one w
  have hd := rc_succ one two
  have hb := op_period_power_count w hr.1 rg
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨L,dbl⟩ := plus g' g'
  obtain ⟨s,hs,gg⟩ := cd_mul w hg hg
  obtain ⟨v,hv,bb⟩ := cd_mul w hb hb
  obtain ⟨t,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨h,gb⟩ := plus g b
  have hh := count_add w hg hb gb
  obtain ⟨a,ha,qa⟩ := residue_gap_dvd w hq.1 hh (az_rotate w dg gb rb) (residue_symm cd)
  obtain ⟨i,hi,ag⟩ := cd_mul w ha hg
  obtain ⟨j,hj,ab⟩ := cd_mul w ha hb
  obtain ⟨x,_,hg'⟩ := cd_mul w hh hg
  obtain ⟨y,_,hb'⟩ := cd_mul w hh hb
  obtain ⟨m,_,gm⟩ := cd_mul w hg hb
  have sm := ad_right w law gb gg (aq_comm w gm (cd_axis w hb)) hg'
  have mv := ad_right w law gb gm bb hb'
  obtain ⟨z,xv⟩ := plus x v
  have sz := residue_add_multiple w hs hq.1 hq.2.1 hj
    (op_reassociate w qa ab hb') (az_rotate w sm mv xv)
  have vz := residue_add_multiple w hv hq.1 hq.2.1 hi
    (op_reassociate w qa ag hg') (an_swap w xv)
  have ng := op_pow_positive w eg
  have gs := divisor_within w hg (aq_live w gg ng ng) ⟨g,hg,gg⟩
  have es := (op_bound w hs one).resolve_left fun se => read_no_back w eg (within_trans w gs se)
  have miss : ¬ CountDvd Q e o r g := fun hit =>
    read_no_back w ⟨d,hd,roc_live w one two,an_swap w dg⟩ (divisor_within w hr.1 ng hit)
  exact ⟨L,s,v,dbl,gg,bb,rpow_add w rg rg dbl bb,residue_trans w hq.1 sz (residue_symm vz),
    hs,es,fun hit => (count_euclid w hr hg hg gg hit).elim miss miss,t,rr,
    op_double_band_square w hg hr.1 ⟨d,hd,an_swap w dg⟩ gg rr⟩

#print axioms op_orbit_step_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
