import BVBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p d x u : X}

/-- Shift the signed numerator by a multiple of the prime, then read the
    remainder of the shifted count times the inverse of the denominator.
    The two division witnesses recover the whole multiple in the gap. -/
theorem bv_reduce (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (hu : Whole Q e o u) (dx : am_mul Q e o d x u) :
    ∃ a, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have shift : ∃ m k s, rc_count Q e o m ∧ rc_count Q e o s ∧
      am_mul Q e o p m k ∧ IntrinsicSum Q u k s := by
    rcases hu with h|⟨m,hm,mu⟩
    · exact ⟨o,o,u,rc_null am_refl,h,am_zero_right w (cd_axis w hp.1),
        (grp.reversible.toProbeSum.zero (ra_origin w) u).2⟩
    obtain ⟨l,hl,le⟩ := (rc_cases hp.1).resolve_left hp.2.1
    obtain ⟨s,hs,lm⟩ := cd_mul w hl hm
    obtain ⟨k,_,pm⟩ := cd_mul w hp.1 hm
    have sm := ad_right w grp le lm am_one_left pm
    exact ⟨m,k,s,hm,hs,pm,an_swap w (ro_back w sm mu)⟩
  obtain ⟨m,k,s,hm,hs,pm,uk⟩ := shift
  have cop : CountCoprime Q e o d p := by
    rintro a ha ad ⟨b,hb,ab⟩
    rcases hp.2.2.2 a b ha hb ab with ae|be
    · exact ae
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
    exact (pd (cd_move w ad ap am_refl)).elim
  obtain ⟨t,ht,v,dt,ve⟩ := count_inverse w hd hp.1 hp.2.1 cop
  obtain ⟨n,hn,ts⟩ := cd_mul w ht hs
  obtain ⟨q,a,hq,ha,ap,_,pq,ra⟩ := residue_exists w hn hp.1 hp.2.1
  obtain ⟨A,_,da⟩ := cd_mul w hd ha
  obtain ⟨_,_,dn⟩ := cd_mul w hd hn
  have an' := residue_add_multiple w ha hp.1 hp.2.1 hq pq (an_swap w ra)
  have As := residue_trans w hp.1 ((bw_cancel w hp hd pd ha hn da dn).mpr an')
    (residue_mul_right w hp.1 hp.2.1 ve hs (am_compose w dt ts dn) am_one_left)
  obtain ⟨i,j,r,⟨hi,_,_,I,pi',Ir⟩,hj,_,_,J,pj,Jr⟩ := As
  -- A = pi + r and u + pm = pj + r, so d(x-a) = p(j-i-m).
  obtain ⟨l,im⟩ := plus i m
  obtain ⟨b,lb⟩ := grp.reversible.onto l j
  obtain ⟨_,lw,_⟩ := grp.inverse l
  have hb := whole_sub w hj (count_add w hi hm im) lw (ro_back w (an_swap w lb) lw)
  obtain ⟨_,pl,_⟩ := am_total w (cd_axis w hp.1) l
  obtain ⟨_,pb,_⟩ := am_total w (cd_axis w hp.1) b
  obtain ⟨z,az⟩ := grp.reversible.onto a x
  obtain ⟨Z,dz,_⟩ := am_total w (cd_axis w hd) z
  obtain ⟨_,Ak⟩ := plus A k
  have Lr := bp_swap w Ir Ak (ag_distrib w im pi' pm pl)
  have NB := bp_swap w (ag_distrib w lb pl pb pj) Jr Lr
  have NZ := bp_swap w (ag_distrib w az da dz dx) uk Ak
  exact ⟨a,ha,ap,z,az,d,b,Z,hd,pd,hb,dz,am_move w pb am_refl am_refl
    (grp.cancel NB NZ am_refl)⟩

#print axioms bv_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
