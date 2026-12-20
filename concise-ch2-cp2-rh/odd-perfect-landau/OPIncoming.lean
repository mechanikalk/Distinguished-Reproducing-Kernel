import OPPowerHit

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

/-- A perfect reading and its endpoint have identical odd prime
    support. Each hit in the reading comes from a different prime
    of the endpoint with its actual full multiplicity. -/
theorem op_incoming (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q) :
    CountDvd Q e o q n ↔
      ∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧
        CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
        DivisorRead Q e o a h b ∧ CountDvd Q e o q b := by
  refine ⟨fun qn => op_donor w read hq (cd_add w qn qn perfect),?_⟩
  rintro ⟨p,k,a,h,b,hp,_,_,tk,pow,power,qb⟩
  have qs := op_donor_return w read hp tk pow power qb
  have hn := (count_read_counts w read.2).1
  have hd := rc_succ (count_one w) two
  obtain ⟨v,_,dv⟩ := cd_mul w hd hn
  have vs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dv) perfect
  apply (count_euclid w hq hd hn (am_move w dv am_refl am_refl vs) qs).resolve_left
  rintro ⟨z,hz,qz⟩
  have ze := (factor_two w hq.1 hz two qz).resolve_left hq.2.2.1
  have dq := am_congr w qz (am_one_right w (cd_axis w hq.1)) am_refl ze
  exact odd (cd_move w (cd_self w hd) am_refl dq)

/-- The exceptional prime must occur in another full power's sum.
    Every such contributing prime is a square modulo the exceptional
    prime, because its own multiplicity is even. -/
theorem op_exceptional (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ q j, CountPrime Q e o q ∧ CountMultiplicity Q e o q n j ∧
      (¬ CountDvd Q e o d j) ∧ TurnRoot Q e o q ∧
      (∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧
        CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
        DivisorRead Q e o a h b ∧ CountDvd Q e o q b) ∧
      ∀ p k a h b, CountPrime Q e o p → (¬ SameRow Q p q) →
        CountMultiplicity Q e o p n k → rpow_at Q e o p k a →
        DivisorRead Q e o a h b → CountDvd Q e o q b →
        CountDvd Q e o d k ∧ ∃ y r, rc_count Q e o y ∧ am_mul Q e o y y r ∧
          CongruentCount Q e o q r p := by
  obtain ⟨q,j,_,_,_,_,_,_,_,_,_,hq,tj,oj,_,_,root,_,_,_,_,_,_,_,_,_,_,_,_,only⟩ :=
    op_special w two three four read odd perfect
  have hd := rc_succ (count_one w) two
  have qn := (multiplicity_support w hq tj).mpr (fun jo => oj (cd_zero w hd jo))
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qn)
  refine ⟨q,j,hq,tj,oj,root,(op_incoming w two read perfect hq oq).mp qn,?_⟩
  intro p k a h b hp pq tk pow power qb
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right
    (fun ok => pq ((only p k hp tk).mp ok))
  exact ⟨dk,op_even_hit w two hp hq pow power dk qb⟩

#print axioms op_incoming
#print axioms op_exceptional
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
