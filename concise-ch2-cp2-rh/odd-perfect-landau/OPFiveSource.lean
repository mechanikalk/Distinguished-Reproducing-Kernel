import OPMissingThree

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

/-- The five obtained by taking four unit steps is the very same
    prime as the norm at two. -/
theorem op_five_prime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q) :
    CountPrime Q e o q := by
  obtain ⟨a,b,c,aa,ab,bc,_,prime,_⟩ := root_examples w
  have ad := (an_group w).single aa two
  have bl := am_congr w ab (op_four w two three four) ad ad
  have cq := (an_group w).single ((ag_rows w bl am_refl am_refl).mp bc) five
  exact ⟨rc_succ (rc_succ (rc_succ (rc_succ (count_one w) two) three) four) five,
    fun qo => prime.2.1 (am_trans cq qo),fun qe => prime.2.2.1 (am_trans cq qe),
    fun x y hx hy xy => prime.2.2.2 x y hx hy (am_move w xy am_refl am_refl (am_rev cq))⟩

/-- If five has odd multiplicity, three enters through the five
    power. A different prime must supply five. Its full chain has
    length divisible by five and begins in the unit class modulo five. -/
theorem op_five_source (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (tj : CountMultiplicity Q e o q n j)
    (oj : ¬ CountDvd Q e o d j) :
    CountDvd Q e o t n ∧ CountDvd Q e o q n ∧ Smaller Q e o t q ∧
    ∃ p k a h b m, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Smaller Q e o q p ∧
      CountMultiplicity Q e o p n k ∧ CountDvd Q e o d k ∧ rpow_at Q e o p k a ∧
      DivisorRead Q e o a h b ∧ CountDvd Q e o q b ∧ CongruentCount Q e o q p e ∧
      IntrinsicSum Q k e m ∧ CountDvd Q e o q m ∧ Within Q e o l k := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hq := op_five_prime w two three four five
  have qn := (multiplicity_support w hq tj).mpr (fun jo => oj (cd_zero w hd jo))
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qn)
  have plus := (an_group w).reversible.toProbeSum.total
  have tq : Smaller Q e o t q := ⟨d,hd,roc_live w (count_one w) two,az_rotate w four two five⟩
  have tn : CountDvd Q e o t n := by
    have ot : ¬ CountDvd Q e o d t := by
      intro dt
      obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) (cd_self w hd) dt three
      exact am_one_live w (rc_injective w two
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
    obtain ⟨k,a,_,h,b,_,_,tk,pow,_,_,power,_⟩ := op_split_read w hq read
    have kj := tally_unique w (hit_weight w q) tk tj
    have ok : ¬ CountDvd Q e o d k := fun dk => oj (cd_move w dk am_refl kj)
    obtain ⟨m,km⟩ := plus k e
    have md := residue_add_right w hd (roc_live w (count_one w) two)
      (op_odd w two (rpow_count pow) ok) (count_one w) km two
    have dm := residue_dvd_transport w hd (residue_symm md) (cd_self w hd)
    obtain ⟨u,qe⟩ := plus q e
    have tt := az_rotate w (az_rotate w four two five) three qe
    have tu := cd_add w (cd_self w ht.1) (cd_self w ht.1) tt
    have tb := (op_minus_hit w two hq ht ot qe tu pow power km).mpr dm
    have qt : ¬ SameRow Q q t := fun eq => read_no_back w tq
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    exact (op_incoming w two read perfect ht ot).mpr ⟨q,k,a,h,b,hq,qn,qt,tk,pow,power,tb⟩
  obtain ⟨p,k,a,h,b,hp,pn,pq,tk,pow,power,qb⟩ :=
    (op_incoming w two read perfect hq oq).mp qn
  obtain ⟨z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,only⟩ :=
    op_special w two three four read odd perfect
  have qz := (only q j hq tj).mp oj
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right
    (fun ok => pq (am_trans ((only p k hp tk).mp ok) (am_rev qz)))
  obtain ⟨m,km⟩ := plus k e
  obtain ⟨pe,qm⟩ := op_five_hit w two three four five hp hq pow power km dk qb
  have lk := (op_shift w (an_swap w five) (an_swap w km)).mp
    (divisor_within w hq.1 (roc_live w (rpow_count pow) km) qm)
  have eq : Smaller Q e o e q := ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,an_swap w five⟩
  obtain ⟨r,x,hr,qr,xe⟩ := (count_class_quotient w hq.1 hq.2.1 (count_one w) eq).mp pe
  have nx : ¬ SameRow Q x o := fun xo => hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  obtain ⟨u,hu,qu⟩ := divisor_within w hq.1 nx ⟨r,hr,qr⟩
  obtain ⟨v,ue⟩ := plus u e
  have qp : Smaller Q e o q p := ⟨v,rc_succ hu ue,roc_live w hu ue,az_rotate w qu ue xe⟩
  exact ⟨tn,qn,tq,p,k,a,h,b,m,hp,pn,qp,tk,dk,pow,power,qb,pe,km,qm,lk⟩

#print axioms op_five_prime
#print axioms op_five_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
