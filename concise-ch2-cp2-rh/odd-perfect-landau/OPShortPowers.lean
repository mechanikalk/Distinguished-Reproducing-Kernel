import OPTwoFactors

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

/-- The full multiplicities remaining when a fourth power is absent.
    The prime q has exponent one. Every other prime present has exponent
    two. The prime three is present in this second group. -/
def OPShortPowers (Q : X → X → Prop) (e o n d t q : X) : Prop :=
  CountPrime Q e o q ∧ CountMultiplicity Q e o q n e ∧ CongruentCount Q e o t q e ∧
    CountMultiplicity Q e o t n d ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p n → (¬ SameRow Q p q) →
      CountMultiplicity Q e o p n d

/-- The ordinary primes of class one modulo three. -/
def OPContributor (Q : X → X → Prop) (e o n t q p : X) : Prop :=
  CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧ CongruentCount Q e o t p e

theorem op_short_powers (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s)
    (miss : ¬ ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) :
    ∃ q, OPShortPowers Q e o n d t q := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  obtain ⟨q,k,_,_,_,_,_,_,_,_,_,hq,tk,_,_,ke,_,_,_,_,_,_,_,_,_,_,_,_,_,only⟩ :=
    op_special w two three four read odd perfect
  have same : SameRow Q k e := by
    apply (hs_row_cases w k e).resolve_right
    intro ne
    obtain ⟨x,qx,xn⟩ := op_high_power w two three four hq tk ne ke
    exact miss ⟨q,x,hq,qx,xn⟩
  have tq : CountMultiplicity Q e o q n e := tally_move w tk am_refl same
  have group : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → (¬ SameRow Q p q) →
      CountMultiplicity Q e o p n d := by
    intro p hp pn pq
    obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) (count_read_counts w read.2).1 read.1
    have dj := (cd_decide w hd (tally_output w (hit_weight w p) tj)).resolve_right
      (fun oj => pq ((only p j hp tj).mp oj))
    rcases (op_even_power w two three four hp pn tj dj).2 with jd|⟨x,px,xn⟩
    · exact tally_move w tj am_refl jd
    exact (miss ⟨p,x,hp,px,xn⟩).elim
  obtain ⟨a,tt,an⟩ := (op_nine_or_fourth w two three four read odd perfect).resolve_right miss
  have tn := cd_trans w (show CountDvd Q e o t a from ⟨t,ht.1,tt⟩) an
  have diff : ¬ SameRow Q q t := by
    intro qt
    have pow := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
    exact read_no_back w ⟨e,count_one w,am_one_live w,two⟩
      ((multiplicity_power_test w ht (multiplicity_move w tq qt) pow).mp an)
  have qn := (multiplicity_support w hq tq).mpr (am_one_live w)
  obtain ⟨p,i,g,h,b,hp,pn,pq,ti,pi,scan,qb⟩ := op_donor w read hq (cd_add w qn qn perfect)
  have id := tally_unique w (hit_weight w p) ti (group p hp pn pq)
  obtain ⟨z,u,pe,pz,ue⟩ := op_square_terms w two hp pi scan id
  have qe := (op_triple_class w two three hq hp.1 pe pz ue qb).resolve_left diff
  exact ⟨q,hq,tq,qe,group t ht tn (fun eq => diff (am_rev eq)),group⟩

#print axioms OPShortPowers
#print axioms OPContributor
#print axioms op_short_powers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
