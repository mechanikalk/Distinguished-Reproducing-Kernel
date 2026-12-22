import OPTailSlope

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

/-- The least prime of a count with B·σ(n) ≥ B·n+n lies at
    most B times the number of distinct prime rows. -/
theorem op_tail_point {B : X} (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (few : OPFew Q e o n k)
    (hB : rc_count Q e o B) (bk : am_mul Q e o B k t)
    (bn : am_mul Q e o B n r) (bs : am_mul Q e o B s u)
    (excess : ∃ i, IntrinsicSum Q r n i ∧ Within Q e o i u) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p t ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q n → Within Q e o p q := by
  obtain ⟨hn,_,hs⟩ := count_read_counts w read.2
  have ne : ¬ SameRow Q n e := by
    intro ne
    obtain ⟨p,hp,pn⟩ := op_tail_pick w read bn bs excess
    obtain ⟨j,hj,pj⟩ := cd_move w pn am_refl ne
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  obtain ⟨p,hp,pn,least⟩ := op_contact_least w hn read.1 ne
  have ht := count_mul w hB few.1 bk
  refine ⟨p,hp,pn,(op_bound w hp.1 ht).resolve_right ?_,least⟩
  intro tp
  have high : ∀ q, CountPrime Q e o q → CountDvd Q e o q n → Smaller Q e o t q :=
    fun q hq qn => (op_bound w hq.1 ht).resolve_left
      (fun qt => read_no_back w tp (within_trans w (least q hq qn) qt))
  obtain ⟨i,ri,iu⟩ := excess
  obtain ⟨l,tk⟩ := (an_group w).reversible.toProbeSum.total t k
  have hr := count_mul w hB hn bn
  obtain ⟨a,_,kr⟩ := cd_mul w few.1 hr
  obtain ⟨b,_,kn⟩ := cd_mul w few.1 hn
  obtain ⟨x,_,ki⟩ := cd_mul w few.1 (count_add w hr hn ri)
  obtain ⟨y,_,ku⟩ := cd_mul w few.1 (count_mul w hB hs bs)
  obtain ⟨z,_,ln⟩ := cd_mul w (count_add w ht few.1 tk) hn
  have kb := aq_comm w bk (cd_axis w few.1)
  have tn := am_compose w kb bn kr
  have ts := am_compose w kb bs ku
  have xz := (an_group w).single (ag_distrib w ri kr kn ki)
    (ad_right w (an_group w) tk tn kn ln)
  exact read_no_back w ((op_tail_slope w read few ht high tk ts ln).2 ne)
    (op_within_mul w few.1 iu (am_move w ki am_refl am_refl xz) ku)

/-- Perfection forces a prime row no larger than the available
    number of distinct prime divisors, regardless of parity. -/
theorem op_tail_perfect (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (few : OPFew Q e o n k) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p k ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q n → Within Q e o p q :=
  op_tail_point w read few (count_one w) am_one_left am_one_left am_one_left
    ⟨s,perfect,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩

#print axioms op_tail_point
#print axioms op_tail_perfect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
