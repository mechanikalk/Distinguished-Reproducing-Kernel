import BCnGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b s r i d u v h j x y : X}

/-- At a prefix of length d there are at most b early charges.
    Allow the ordinary charge at every step, including the early ones. -/
def BCnCollected (Q : X → X → Prop) (e o b s r d u v : X) : Prop :=
  ∃ i x y t, rc_count Q e o i ∧ Within Q e o i b ∧ Within Q e o i d ∧
    am_mul Q e o s i x ∧ am_mul Q e o r d y ∧ IntrinsicSum Q x y t ∧ BCnGap Q e o u v t

theorem bcn_collect_step (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hs : rc_count Q e o s) (hr : rc_count Q e o r)
    (hi : rc_count Q e o i) (id' : IntrinsicSum Q i e d)
    (old : BCnCollected Q e o b s r i u v)
    (uh : IntrinsicSum Q u h x) (vj : IntrinsicSum Q v j y)
    (cost : (Within Q e o d b → BCnGap Q e o h j s) ∧
      (Within Q e o b d → BCnGap Q e o h j r)) :
    BCnCollected Q e o b s r d x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ hi id'
  obtain ⟨k,a,g,t,hk,kb,ki,sk,ri,ag,gap⟩ := old
  obtain ⟨q,_,rd⟩ := cd_mul w hr hd
  have gr := ag_distrib w id' ri (am_one_right w (cd_axis w hr)) rd
  obtain ⟨z,hz,dz|bz⟩ := rc_distance w hd hb
  · have db : Within Q e o d b := ⟨z,hz,dz⟩
    obtain ⟨l,kl⟩ := plus k e
    have ld := bds_harmonic_add w ki (bo_inside w) kl id'
    obtain ⟨m,_,sl⟩ := cd_mul w hs (rc_succ hk kl)
    have as' := ag_distrib w kl sk (am_one_right w (cd_axis w hs)) sl
    obtain ⟨p,mg⟩ := plus m g
    obtain ⟨f',mq⟩ := plus m q
    have small := bcn_gap_add w gap (cost.1 db) uh vj (bp_swap w as' mg ag)
    exact ⟨l,m,q,f',rc_succ hk kl,within_trans w ld db,ld,sl,rd,mq,
      bcn_gap_extent w ⟨r,hr,defect_assoc w mg gr mq⟩ small⟩
  obtain ⟨p,aq⟩ := plus a q
  exact ⟨k,a,q,p,hk,kb,within_trans w ki ⟨e,count_one w,id'⟩,sk,rd,aq,
    bcn_gap_add w gap (cost.2 ⟨z,hz,bz⟩) uh vj (defect_assoc w ag gr aq)⟩

#print axioms BCnCollected
#print axioms bcn_collect_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
