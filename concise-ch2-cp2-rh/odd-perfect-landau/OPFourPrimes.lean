import OPThreshold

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

/-- The prime of odd multiplicity is five, thirteen, or at
    least seventeen. Five forces another prime through a short
    chain. Thirteen forces seven. In both remaining cases three
    passes leave a proper divisor with a new prime in its quotient. -/
theorem op_four_primes (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ p q r z, CountPrime Q e o p ∧ CountDvd Q e o p n ∧
      CountPrime Q e o q ∧ CountDvd Q e o q n ∧ CountPrime Q e o r ∧ CountDvd Q e o r n ∧
      CountPrime Q e o z ∧ CountDvd Q e o z n ∧
      (¬ SameRow Q q p) ∧ (¬ SameRow Q r p) ∧ (¬ SameRow Q r q) ∧
      (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  obtain ⟨m,five⟩ := plus l e
  obtain ⟨v,seven⟩ := plus t l
  obtain ⟨a,ll⟩ := plus l l
  obtain ⟨b,la⟩ := plus l a
  obtain ⟨g,bl⟩ := plus b l
  obtain ⟨i,ge⟩ := plus g e
  obtain ⟨j,ae⟩ := plus a e
  obtain ⟨u,be⟩ := plus b e
  have five' := az_rotate w four two five
  have self : ∀ x, Within Q e o x x :=
    fun _ => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have back : ∀ x y, SameRow Q x y → Within Q e o x y :=
    fun _ _ same => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr same⟩
  have finish : ∀ p q r, CountPrime Q e o p → CountDvd Q e o p n →
      CountPrime Q e o q → CountDvd Q e o q n → CountPrime Q e o r → CountDvd Q e o r n →
      (¬ SameRow Q q p) → (¬ SameRow Q r p) → (¬ SameRow Q r q) → Within Q e o t p →
      ((Within Q e o m q ∧ Within Q e o i r) ∨ (Within Q e o v q ∧ Within Q e o j r)) →
      ∃ p q r z, CountPrime Q e o p ∧ CountDvd Q e o p n ∧
        CountPrime Q e o q ∧ CountDvd Q e o q n ∧ CountPrime Q e o r ∧ CountDvd Q e o r n ∧
        CountPrime Q e o z ∧ CountDvd Q e o z n ∧
        (¬ SameRow Q q p) ∧ (¬ SameRow Q r p) ∧ (¬ SameRow Q r q) ∧
        (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r := by
    intro p q r hp pn hq qn hr rn qp rp rq tp test
    obtain ⟨z,hz,zn,zp,zq,zr⟩ := op_thresholds w two three four five seven ll la bl ge ae
      read perfect hp hq hr tp test
    exact ⟨p,q,r,z,hp,pn,hq,qn,hr,rn,hz,zn,qp,rp,rq,zp,zq,zr⟩
  obtain ⟨r,k,_,_,_,_,_,_,_,_,_,hr,tk,ok,re,_⟩ := op_special w two three four read odd perfect
  have rn := (multiplicity_support w hr tk).mpr (fun ko => ok (cd_zero w hd ko))
  rcases op_small_special w two three four five ll la bl ge be hr re with rm|ru|ir
  · obtain ⟨tn,mn,tm,p,z,hp,pn,mp,hz,zn,zt,zm,zp⟩ :=
      op_fourth_five w two three four five read odd perfect (multiplicity_move w tk rm) ok
    have mt : ¬ SameRow Q m t := fun eq => read_no_back w tm (back m t eq)
    have pm : ¬ SameRow Q p m := fun eq => read_no_back w mp (back p m eq)
    have pt : ¬ SameRow Q p t := fun eq => read_no_back w mp (within_trans w
      (back p t eq) ⟨d,hd,five'⟩)
    exact ⟨t,m,p,z,ht,tn,op_five_prime w two three four five,mn,hp,pn,hz,zn,mt,pt,pm,zt,zm,zp⟩
  · have br := (ag_rows w am_refl am_refl (am_rev ru)).mp be
    have hv := op_seven_prime w two three four seven
    have vn := op_thirteen w two three four seven ll la br read odd perfect hr tk ok
    have jr := (op_shift w (an_swap w ae) (an_swap w br)).mpr
      (show Within Q e o a b from ⟨l,hl,an_swap w la⟩)
    have va := bezout_translate w four (an_swap w seven) ll
    have rv : ¬ SameRow Q r v := fun eq => read_no_back w
      ⟨d,hd,roc_live w (count_one w) two,az_rotate w va two ae⟩ (within_trans w jr (back r v eq))
    obtain ⟨p,hp,pn,pr,pv⟩ := op_third w two odd read perfect hr rn hv vn rv
    have tp := (op_odd_prime_gap w two three five' hp (fun dp => odd (cd_trans w dp pn))).1
    exact finish p v r hp pn hv vn hr rn (fun vp => pv (am_rev vp))
      (fun rp => pr (am_rev rp)) rv tp (.inr ⟨self v,jr⟩)
  obtain ⟨p,hp,pn,pr⟩ := op_other w read perfect hr rn
  obtain ⟨q,hq,qn,qp,qr⟩ := op_third w two odd read perfect hp pn hr rn pr
  rcases op_prime_order w two three five' hq hp (fun dq => odd (cd_trans w dq qn))
    (fun dp => odd (cd_trans w dp pn)) qp with ⟨tq,mp⟩|⟨tp,mq⟩
  · exact finish q p r hq qn hp pn hr rn (fun pq => qp (am_rev pq))
      (fun rq => qr (am_rev rq)) (fun rp => pr (am_rev rp)) tq (.inl ⟨mp,ir⟩)
  exact finish p q r hp pn hq qn hr rn qp (fun rp => pr (am_rev rp))
    (fun rq => qr (am_rev rq)) tp (.inl ⟨mq,ir⟩)

#print axioms op_four_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
