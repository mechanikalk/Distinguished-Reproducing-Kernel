import OPTailExcess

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

/-- Choose the prime cutoff before n. With at most k distinct
    prime rows, B·n+n ≤ B·σ(n) forces a prime through the cutoff.
    In the recursive step the remaining allowance is one row
    smaller and the new excess coefficient is B+B. -/
theorem op_tail_small {B : X} (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hB : rc_count Q e o B) :
    ∃ L, rc_count Q e o L ∧ ∀ n c s r u,
      DivisorRead Q e o n c s → OPFew Q e o n k →
      am_mul Q e o B n r → am_mul Q e o B s u →
      (∃ i, IntrinsicSum Q r n i ∧ Within Q e o i u) →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p L := by
  refine rc_induct hk (fun j => ∀ B, rc_count Q e o B →
    ∃ L, rc_count Q e o L ∧ ∀ n c s r u,
      DivisorRead Q e o n c s → OPFew Q e o n j →
      am_mul Q e o B n r → am_mul Q e o B s u →
      (∃ i, IntrinsicSum Q r n i ∧ Within Q e o i u) →
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ Within Q e o p L) ?_ ?_ B hB
  · intro j jo B _
    refine ⟨o,rc_null am_refl,?_⟩
    intro n c s r t read few bn bs excess
    obtain ⟨p,hp,pn⟩ := op_tail_pick w read bn bs excess
    obtain ⟨l,le,rest⟩ := op_tail_remove w few hp pn
      (show CountDvd Q e o e n from ⟨n,(count_read_counts w read.2).1,am_one_left⟩)
      (fun ⟨y,hy,py⟩ => hp.2.2.1 (factor_one w hp.1 hy py).1)
    exact (roc_live w rest.1 le jo).elim
  intro i j _ ih ij B hB
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨D',bb⟩ := plus B B
  obtain ⟨C,de⟩ := plus D' e
  have hd := count_add w hB hB bb
  have hc := rc_succ hd de
  obtain ⟨L,hL,small⟩ := ih D' hd
  obtain ⟨z,cl⟩ := plus C L
  refine ⟨z,count_add w hc hL cl,?_⟩
  intro n c s r t read few bn bs excess
  obtain ⟨p,hp,pn⟩ := op_tail_pick w read bn bs excess
  rcases op_bound w hp.1 hc with pc|cp
  · exact ⟨p,hp,pn,within_trans w pc ⟨L,hL,cl⟩⟩
  obtain ⟨k,a,m,h,b,g,u,_,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have mn : CountDvd Q e o m n := ⟨a,(count_read_counts w power.2).1,aq_comm w am (cd_axis w hm)⟩
  obtain ⟨l,le,rest⟩ := op_tail_remove w few hp pn mn free
  have next : OPFew Q e o m i := op_tail_move w rest (rc_injective w le ij am_refl)
  obtain ⟨v,_,dm⟩ := cd_mul w hd hm
  obtain ⟨y,_,du⟩ := cd_mul w hd hu
  obtain ⟨q,hq,qm,ql⟩ := small m g u v y base next dm du
    (op_tail_excess w hB bb de read bn bs excess hp cp pow power base am bu dm du)
  exact ⟨q,hq,cd_trans w qm mn,within_trans w ql ⟨C,hc,an_swap w cl⟩⟩

#print axioms op_tail_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
