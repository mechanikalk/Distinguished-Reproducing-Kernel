import OPNonprimeSum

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

/-- The two other primes at an odd perfect endpoint both divide
    the cofactor. Its divisor sum therefore cannot be a prime. -/
theorem op_complement (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (base : DivisorRead Q e o m j u) (pm : am_mul Q e o p m n) :
    ¬ CountPrime Q e o u := by
  have hm := (count_read_counts w base.2).1
  have pn : CountDvd Q e o p n := ⟨m,hm,pm⟩
  have transfer : ∀ q, CountPrime Q e o q → CountDvd Q e o q n →
      (¬ SameRow Q q p) → CountDvd Q e o q m := by
    intro q hq qn qp
    apply (count_euclid w hq hp.1 hm pm qn).resolve_left
    rintro ⟨v,hv,qv⟩
    have ve := (hp.2.2.2 q v hq.1 hv qv).resolve_left hq.2.2.1
    exact qp (am_rev (am_congr w qv (am_one_right w (cd_axis w hq.1)) am_refl ve))
  obtain ⟨q,hq,qn,qp⟩ := op_other w read perfect hp pn
  obtain ⟨r,hr,rn,rq,rp⟩ := op_third w two odd read perfect hq qn hp pn qp
  exact op_nonprime_sum w base hq (transfer q hq qn qp) hr (transfer r hr rn rp) rq

/-- A prime divisor cannot exceed its complementary factor. If it
    appears only once, the complement reaches at least p+1. -/
theorem op_prime_limit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) :
    Within Q e o p m ∧ ((¬ CountDvd Q e o p m) → Smaller Q e o p m) := by
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w pm).mpr (.inr mo))
  rcases cd_decide w hp.1 hm with div|free
  · exact ⟨divisor_within w hp.1 nm div,fun no => (no div).elim⟩
  obtain ⟨h,b,power,_⟩ := divisor_read_exists w hp.1 hp.2.1
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  have pe := (divisor_prime w hp power).2
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp ⟨m,hm,pm⟩)
  have hd := rc_succ (count_one w) two
  have bd := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two hp.1 op') (count_one w) pe two
  obtain ⟨r,hr,dr⟩ := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  obtain ⟨v,hv,pv,rv⟩ := (op_exchange w two hp (rpow_one w (cd_axis w hp.1))
    pm free power base read hr dr).mp perfect
  have mr : ¬ SameRow Q m r := by
    intro same
    have nr : ¬ SameRow Q r o := fun ro => nm (am_trans same ro)
    have ve := (am_cancel w nr rv (am_one_right w (cd_axis w hr))).mpr same
    have up := am_congr w pv (am_one_right w (cd_axis w hp.1)) am_refl ve
    have prime : CountPrime Q e o u :=
      ⟨(count_read_counts w base.2).2.2,fun uo => hp.2.1 (am_trans (am_rev up) uo),
        fun ue => hp.2.2.1 (am_trans (am_rev up) ue),
        fun x y hx hy xy => hp.2.2.2 x y hx hy (am_move w xy am_refl am_refl up)⟩
    exact op_complement w two read odd perfect hp base pm prime
  have rr := ad_right w (an_group w) two am_one_left am_one_left dr
  obtain ⟨k,hk,bk⟩ := op_twice w hr nm ⟨v,hv,rv⟩ mr rr
  obtain ⟨t,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have pt := az_rotate w pe (an_swap w ke) bk
  exact ⟨⟨t,rc_succ hk ke,pt⟩,fun _ => ⟨t,rc_succ hk ke,roc_live w hk ke,pt⟩⟩

/-- On the even part of the unit column the norm is odd. A prime
    outside the input excludes perfection, whether or not it is the
    whole norm. -/
theorem op_outside (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (pb : CountDvd Q e o p b)
    (read : DivisorRead Q e o b c s) : ¬ IntrinsicSum Q b b s := by
  intro perfect
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d b := by
    intro db
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) db ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  have nx : ¬ SameRow Q x o := by
    intro xo
    have ao := (am_zero w xx).mpr (.inl xo)
    have eb := (rc_add_zero w ao).mp (an_swap w ae)
    obtain ⟨j,hj,pj⟩ := cd_move w pb am_refl (am_rev eb)
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  obtain ⟨q,hq,pq⟩ := pb
  have pm := (op_prime_limit w two read odd perfect hp hq pq).1
  exact read_no_back w xp (within_trans w pm (op_large w hx nx xx ae hp xp hq pq).1)

#print axioms op_complement
#print axioms op_prime_limit
#print axioms op_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
