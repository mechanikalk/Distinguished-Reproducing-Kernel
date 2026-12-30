import BYAnchor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d n p q t : X}

/-- Below the second count the remainder is blank or the unit.
    In either case squaring preserves that remainder. -/
theorem by_idempotent (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (hc : rc_count Q e o c) (cc : am_mul Q e o c c t) :
    CongruentCount Q e o p c t := by
  have grp := an_group w
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨a,r,div⟩ := residue_exists w hc hp np
  have cr : CongruentCount Q e o p c r :=
    ⟨a,o,r,div,rc_null am_refl,div.2.1,div.2.2.1,o,am_zero_right w (cd_axis w hp),
      (grp.reversible.toProbeSum.zero (ra_origin w) r).1⟩
  obtain ⟨v,hv,nv,rv⟩ := div.2.2.1
  obtain ⟨u,hu,uv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨_,ru⟩ := grp.reversible.toProbeSum.total r u
  have eq := rc_injective w (defect_assoc w ru uv rv) two am_refl
  have rr : am_mul Q e o r r r := by
    rcases count_partition w div.2.1 hu ((ag_rows w am_refl am_refl eq).mp ru)
      with ⟨ro,_⟩|⟨re,_⟩
    · exact am_move w am_zero_left (am_rev ro) am_refl (am_rev ro)
    exact am_move w am_one_left (am_rev re) am_refl am_refl
  exact residue_trans w hp cr (residue_symm (residue_mul w hp np cr cr cc rr))

/-- At two the point (0,c) is critical. At three the anchor works,
    and at a prime dividing d the blank point works. Elsewhere
    the two vanishing linear terms would force p to divide d³. -/
theorem by_critical (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c) (hp : CountPrime Q e o p) :
    BQCritical Q e o p c ↔ SameRow Q p n ∨ SameRow Q p q ∨ CountDvd Q e o p d := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hn : CountPrime Q e o n :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,
      fun ne => am_one_live w (rc_injective w two (zero e).1 ne),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have three := an_swap w en
  have hq := count_prime_three w two three
  obtain ⟨j,dd,dj⟩ := id cube
  have hj := count_mul w hd hd dd
  have hc := count_mul w hd hj dj
  constructor
  · rintro ⟨x,y,r,s,t,u,hx,hy,pt,xx,rr,sr,yy,pt',pu⟩
    rcases count_euclid w hp hn.1 hy ((ri_double w two).mpr yy) pu with pn|py
    · exact .inl (bhc_prime w hp hn pn)
    have hr := count_mul w hx hx xx
    obtain ⟨v,_,qr⟩ := cd_mul w hq.1 hr
    have vt := grp.single (ad_right w grp three ((ri_double w two).mpr rr) am_one_left qr) sr
    rcases count_euclid w hp hq.1 hr qr (cd_move w pt' am_refl (am_rev vt)) with pq|pr
    · exact .inr (.inl (bhc_prime w hp hq pq))
    obtain ⟨a,b,z,⟨l,xl,xa⟩,ac,yz,con⟩ := pt
    have pa := cd_trans w ((bhc_square w hp hx xx).mp pr) ⟨l,count_mul w hx hx xl,xa⟩
    have pz := (bhc_square w hp hy yz).mpr py
    have pb := residue_dvd_transport w hp.1 (residue_symm con) pz
    have pc := cd_diff w hp.1 hc pa pb ac
    exact .inr (.inr ((count_euclid w hp hd hj dj pc).elim (fun h => h) (bhc_square w hp hd dd).mp))
  have ho : rc_count Q e o o := rc_null am_refl
  have po : CountDvd Q e o p o := cd_zero w hp.1 am_refl
  rintro (pn|pq|pd)
  · obtain ⟨z,_,cc⟩ := cd_mul w hc hc
    obtain ⟨u,_,pc⟩ := cd_mul w hp.1 hc
    have two' := (ag_rows w am_refl am_refl (am_rev pn)).mp two
    exact ⟨o,c,o,o,o,u,ho,hc,
      ⟨o,c,z,⟨o,am_zero_left,am_zero_left⟩,(zero c).1,cc,by_idempotent w two' hc cc⟩,
      am_zero_left,(zero o).1,(zero o).1,(ri_double w two').mp pc,po,c,hc,pc⟩
  · obtain ⟨k,hk,_,_,pt⟩ := by_anchor w hd cube hp
    obtain ⟨r,hr,kk⟩ := cd_mul w hk hk
    obtain ⟨s,rr⟩ := grp.reversible.toProbeSum.total r r
    obtain ⟨t,_,qr⟩ := cd_mul w hq.1 hr
    have sr := ad_right w grp three ((ri_double w two).mpr rr) am_one_left qr
    exact ⟨k,o,r,s,t,o,hk,ho,pt,kk,rr,sr,(zero o).1,
      ⟨r,hr,am_move w qr (am_rev pq) am_refl am_refl⟩,po⟩
  obtain ⟨v,hv,pv⟩ := cd_trans w pd ⟨j,hj,dj⟩
  have co := residue_symm (residue_add_multiple w ho hp.1 hp.2.1 hv pv (zero c).1)
  exact ⟨o,o,o,o,o,o,ho,ho,
    ⟨o,c,o,⟨o,am_zero_left,am_zero_left⟩,(zero c).1,am_zero_left,co⟩,
    am_zero_left,(zero o).1,(zero o).1,(zero o).1,po,po⟩

#print axioms by_idempotent
#print axioms by_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
