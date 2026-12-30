import OPPrimeLimit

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


/-- On the even inputs a prime of the current norm has appeared
    earlier exactly when the input has reached that prime. -/
theorem op_earlier (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) :
    Within Q e o p x ↔
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s := by
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dp pb) ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  obtain ⟨r,u,v,hr,_,dr,rp,rr,ue,pv,only⟩ := op_single_root w two hp odd ⟨x,a,b,hx,xx,ae,pb⟩
  constructor
  · intro px
    have rx := (op_bound w hx hr).resolve_left (fun xr => read_no_back w rp (within_trans w px xr))
    exact ⟨r,u,v,hr,dr,rx,rr,ue,pv⟩
  rintro ⟨y,c,s,hy,dy,yx,yy,ce,ps⟩
  apply (op_bound w hp.1 hx).resolve_right
  intro xp
  obtain ⟨k,hk,_,yk⟩ := id yx
  have yp := (op_bound w hp.1 hy).resolve_left
    (fun py => read_no_back w xp (within_trans w py ⟨k,hk,yk⟩))
  have eq := am_trans (only x a b hx dx xp xx ae pb) (am_rev (only y c s hy dy yp yy ce ps))
  exact read_no_back w yx ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩

/-- Test only pairs of readings. A shared divisor other than one
    supplies a shared prime. The converse recovers an earlier input
    for every prime through the present coordinate. -/
theorem op_history (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    CountPrime Q e o b ↔
      ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Smaller Q e o y x →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s := by
  have nb := roc_live w (count_mul w hx hx xx) ae
  constructor
  · intro prime y c s hy dy yx yy ce r hr rb rs
    apply (hs_row_cases w r e).resolve_right
    intro re
    have nr : ¬ SameRow Q r o := by
      obtain ⟨_,_,prod⟩ := rb
      exact fun ro => nb ((am_zero w prod).mpr (.inl ro))
    obtain ⟨p,hp,pr⟩ := count_prime_factor w hr nr re
    have pb := cd_trans w pr rb
    have px := (op_earlier w two hx dx xx ae hp pb).mpr ⟨y,c,s,hy,dy,yx,yy,ce,cd_trans w pr rs⟩
    exact (op_sieve w hx nx xx ae).mp prime p hp px pb
  intro cop
  apply (op_sieve w hx nx xx ae).mpr
  intro p hp px pb
  obtain ⟨y,c,s,hy,dy,yx,yy,ce,ps⟩ := (op_earlier w two hx dx xx ae hp pb).mp px
  exact hp.2.2.1 (cop y c s hy dy yx yy ce p hp.1 pb ps)

/-- After removing the prime above the input, the primes of the
    remaining factor are precisely the earlier hits of this norm. -/
theorem op_previous_factors (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q b) (hr : CountPrime Q e o r) :
    CountDvd Q e o r q ↔ CountDvd Q e o r b ∧
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o r s := by
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx) ae
    ((am_zero w pq).mpr (.inr qo))
  constructor
  · intro rq
    have rb := cd_trans w rq ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
    have qx := (op_large w hx nx xx ae hp xp hq pq).1
    exact ⟨rb,(op_earlier w two hx dx xx ae hr rb).mp
      (within_trans w (divisor_within w hr.1 nq rq) qx)⟩
  rintro ⟨rb,seen⟩
  have rx := (op_earlier w two hx dx xx ae hr rb).mpr seen
  apply (count_euclid w hr hp.1 hq pq rb).resolve_left
  rintro ⟨k,hk,rk⟩
  have ke := (hp.2.2.2 r k hr.1 hk rk).resolve_left hr.2.2.1
  have pr := am_congr w rk (am_one_right w (cd_axis w hr.1)) am_refl ke
  exact read_no_back w xp (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pr⟩ rx)

/-- At a perfect value on the even inputs every prime has appeared
    before. A different earlier point may be needed for each prime. -/
theorem op_perfect_history (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (read : DivisorRead Q e o b j u) (perfect : IntrinsicSum Q b b u)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) :
    ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s := by
  apply (op_earlier w two hx dx xx ae hp pb).mp
  exact (op_bound w hp.1 hx).resolve_right
    (fun xp => op_outside w two hx dx xx ae hp xp pb read perfect)

#print axioms op_earlier
#print axioms op_history
#print axioms op_previous_factors
#print axioms op_perfect_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
