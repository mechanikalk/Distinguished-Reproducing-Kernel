import BQCell
import CountRoot
import BHCBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c n p q : X}

/-- The two linear terms in FibreCritical both have blank remainder
    at a point of the reduced cubic. -/
def BQCritical (Q : X → X → Prop) (e o p c : X) : Prop :=
  ∃ x y r s t u, rc_count Q e o x ∧ rc_count Q e o y ∧ BQPoint Q e o p c x y ∧
    am_mul Q e o x x r ∧ IntrinsicSum Q r r s ∧ IntrinsicSum Q s r t ∧
    IntrinsicSum Q y y u ∧ CountDvd Q e o p t ∧ CountDvd Q e o p u

/-- Away from two and three the linear terms force the cube and
    the square to vanish together, hence also the constant term.
    At two the blank point works, and at three the unit and blank work. -/
theorem bq_critical (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (cube : hs_cube Q e o n c)
    (hp : CountPrime Q e o p) :
    BQCritical Q e o p c ↔ SameRow Q p n ∨ SameRow Q p q := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have three := an_swap w en
  have hq := count_prime_three w two three
  obtain ⟨j,nn,nj⟩ := id cube
  have hj := count_mul w prime.1 prime.1 nn
  constructor
  · rintro ⟨x,y,r,s,t,u,hx,hy,pt,xx,rr,sr,yy,pt',pu⟩
    rcases count_euclid w hp prime.1 hy ((ri_double w two).mpr yy) pu with pn|py
    · exact .inl (bhc_prime w hp prime pn)
    have hr := count_mul w hx hx xx
    obtain ⟨v,_,qr⟩ := cd_mul w hq.1 hr
    have vt := grp.single (ad_right w grp three ((ri_double w two).mpr rr) am_one_left qr) sr
    rcases count_euclid w hp hq.1 hr qr (cd_move w pt' am_refl (am_rev vt)) with pq|pr
    · exact .inr (bhc_prime w hp hq pq)
    obtain ⟨a,b,d,⟨l,xl,xa⟩,ac,yd,con⟩ := pt
    have pa := cd_trans w ((bhc_square w hp hx xx).mp pr) ⟨l,count_mul w hx hx xl,xa⟩
    have pd := (bhc_square w hp hy yd).mpr py
    have pb := residue_dvd_transport w hp.1 (residue_symm con) pd
    have pc := cd_diff w hp.1 (count_mul w prime.1 hj nj) pa pb ac
    exact .inl (bhc_prime w hp prime
      ((count_euclid w hp prime.1 hj nj pc).elim (fun h => h) (bhc_square w hp prime.1 nn).mp))
  have ho : rc_count Q e o o := rc_null am_refl
  have po : CountDvd Q e o p o := cd_zero w hp.1 am_refl
  rintro (pn|pq)
  · have co := residue_symm (residue_add_multiple w ho hp.1 hp.2.1 hj
      (am_move w nj (am_rev pn) am_refl am_refl) (zero c).1)
    exact ⟨o,o,o,o,o,o,ho,ho,
      ⟨o,c,o,⟨o,am_zero_left,am_zero_left⟩,(zero c).1,am_zero_left,co⟩,
      am_zero_left,(zero o).1,(zero o).1,(zero o).1,po,po⟩
  obtain ⟨m,_,qq⟩ := cd_mul w hq.1 hq.1
  have mo := residue_symm (residue_add_multiple w ho hp.1 hp.2.1 hq.1
    (am_move w qq (am_rev pq) am_refl am_refl) (zero m).1)
  exact ⟨e,o,e,n,q,o,count_one w,ho,
    ⟨e,m,o,⟨e,am_one_left,am_one_left⟩,an_swap w (bsd_eight w two three cube qq),am_zero_left,mo⟩,
    am_one_left,two,three,(zero o).1,cd_move w (cd_self w hp.1) am_refl pq,po⟩

#print axioms BQCritical
#print axioms bq_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
