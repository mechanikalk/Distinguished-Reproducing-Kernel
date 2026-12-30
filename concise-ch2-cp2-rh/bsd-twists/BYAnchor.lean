import BXReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d p x y : X}

/-- Complete the remainder of d to the prime, using the blank when
    p divides d. The squares of k and d
    then agree modulo p, so k³+d³ has the same remainder as (k+d)d². -/
theorem by_anchor (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c) (hp : CountPrime Q e o p) :
    ∃ k, rc_count Q e o k ∧ Smaller Q e o k p ∧
      (∃ r, IntrinsicSum Q k d r ∧ CountDvd Q e o p r) ∧ BQPoint Q e o p c k o := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have complement : ∃ k r, rc_count Q e o k ∧ Smaller Q e o k p ∧
      IntrinsicSum Q k d r ∧ CountDvd Q e o p r := by
    obtain ⟨i,a,hi,ha,⟨b,hb,_,ab⟩,l,pi',la⟩ := residue_exists w hd hp.1 hp.2.1
    rcases hs_row_cases w a o with ao|na
    · exact ⟨o,d,rc_null am_refl,⟨p,hp.1,hp.2.1,(zero p).1⟩,(zero d).1,
        i,hi,am_move w pi' am_refl am_refl ((rc_add_zero w ao).mp la)⟩
    obtain ⟨r,db⟩ := grp.reversible.toProbeSum.total d b
    exact ⟨b,r,hb,⟨a,ha,na,an_swap w ab⟩,an_swap w db,
      cd_add w ⟨i,hi,pi'⟩ (cd_self w hp.1) (az_rotate w la ab db)⟩
  obtain ⟨k,r,hk,kp,kd,pr⟩ := complement
  have hr := count_add w hk hd kd
  obtain ⟨j,dd,dj⟩ := cube
  have hj := count_mul w hd hd dd
  obtain ⟨i,hi,kk⟩ := cd_mul w hk hk
  have ij : CongruentCount Q e o p i j := by
    obtain ⟨t,ht,gap⟩ := rc_distance w hk hd
    obtain ⟨s,_,tr⟩ := cd_mul w ht hr
    obtain ⟨v,hv,pv⟩ := cd_trans w pr ⟨t,ht,aq_comm w tr (cd_axis w hr)⟩
    rcases gap with kt|dt
    · exact residue_add_multiple w hi hp.1 hp.2.1 hv pv (bp_square_gap w kk dd kd kt tr)
    exact residue_symm (residue_add_multiple w hj hp.1 hp.2.1 hv pv
      (bp_square_gap w dd kk (an_swap w kd) dt tr))
  obtain ⟨a,_,ki⟩ := cd_mul w hk hi
  obtain ⟨b,_,kj⟩ := cd_mul w hk hj
  obtain ⟨m,_,rj⟩ := cd_mul w hr hj
  obtain ⟨l,ac⟩ := grp.reversible.toProbeSum.total a c
  have ab := residue_mul_right w hp.1 hp.2.1 ij hk
    (aq_comm w ki (cd_axis w hi)) (aq_comm w kj (cd_axis w hj))
  have lm := residue_add_right w hp.1 hp.2.1 ab (count_mul w hd hj dj)
    ac (ad_right w grp kd kj dj rj)
  obtain ⟨v,hv,pv⟩ := cd_trans w pr ⟨j,hj,rj⟩
  have om := residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hv pv (zero m).1
  exact ⟨k,hk,kp,⟨r,kd,pr⟩,a,l,o,⟨i,kk,ki⟩,ac,am_zero_left,
    residue_trans w hp.1 lm (residue_symm om)⟩

theorem by_blank (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (yp : Smaller Q e o y p) (left : BQPoint Q e o p c x y)
    (anchor : BQPoint Q e o p c x o) : SameRow Q y o := by
  have op : Smaller Q e o o p :=
    ⟨p,hp.1,hp.2.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1⟩
  apply (bq_roots w hp hx hy (rc_null am_refl) yp op left anchor).resolve_right
  intro yo
  obtain ⟨v,_,nv,yv⟩ := yp
  exact nv ((an_group w).cancel yv yo am_refl)

#print axioms by_anchor
#print axioms by_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
