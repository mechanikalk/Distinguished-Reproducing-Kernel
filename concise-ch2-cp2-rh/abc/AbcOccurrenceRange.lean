import AbcOccurrenceWeight
import AbcOccurrenceTransfer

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

/-- For fixed d,q,k there is one coefficient on the entire family
    c ≤ r (d^j t)^q. Here j counts distinct primes and t is forced
    by n as the least common multiple of its positive multiplicities. -/
def AbcOccurrenceHeight (Q : X → X → Prop) (e o d q k h : X) : Prop :=
  ∀ a b c n r j t v z s y, AbcPoint Q e o a b c n r →
    CountLength Q e o r j → AbcOccurrenceMinimum Q e o n t →
    rpow_at Q e o d j v → am_mul Q e o v t z → rpow_at Q e o z q s →
    am_mul Q e o s r y → Within Q e o c y → AbcEstimate Q e o c r k h

theorem abc_occurrence_height (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (hk : rc_count Q e o k) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ AbcOccurrenceHeight Q e o d q k H := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨b',four⟩ := plus i i
  obtain ⟨l,kl⟩ := plus k e
  have hi := rc_succ (count_one w) two
  have nb' := abc_add_live w hi hi (roc_live w (count_one w) two) four
  obtain ⟨m,hm,lb⟩ := cd_mul w (rc_succ hk kl) (count_add w hi hi four)
  obtain ⟨K,hK,qm⟩ := cd_mul w hq hm
  have nK := aq_live w qm nq (aq_live w lb (roc_live w hk kl) nb')
  obtain ⟨H,hH,nH,all⟩ := abc_occurrence_weight w hd nd hK nK
  refine ⟨H,hH,nH,?_⟩
  intro a b c n r j t v z s y point len least dj vt zq sr cy
  obtain ⟨_,_,hn,nn,_⟩ := abc_positive w point
  have hz := count_mul w (abc_power_count w hd dj) least.1 vt
  have nz := aq_live w vt (abc_power_live w hd nd dj) least.2.1
  have hs := abc_power_count w hz zq
  have ns := abc_power_live w hz nz zq
  obtain ⟨x,sm,_⟩ := abc_power w hs ns hm
  obtain ⟨A,_,Hn⟩ := cd_mul w hH hn
  have xA := all n r j t v z x A hn nn point.2.2.2.2.2.2.2 len least dj vt
    (abc_power_iterate w zq sm qm) Hn
  exact abc_occurrence_transfer w point hk kl two four lb hH nH hs ns sm Hn xA sr cy

def AbcOccurrenceRange (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
    ∃ t, AbcOccurrenceMinimum Q e o n t ∧
      (∀ s, AbcOccurrenceMinimum Q e o n s → SameRow Q t s) ∧
      ∀ r u g h, AbcOccurrenceData Q e o n r u g h → CountDvd Q e o h t) ∧
  (∀ d k, rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ∀ n r j t v z x y,
      rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
      CountLength Q e o r j → AbcOccurrenceMinimum Q e o n t →
      rpow_at Q e o d j v → am_mul Q e o v t z →
      rpow_at Q e o z k x → am_mul Q e o H n y → Within Q e o x y) ∧
  ∀ d q k, rc_count Q e o d → (¬ SameRow Q d o) →
    rc_count Q e o q → (¬ SameRow Q q o) → rc_count Q e o k →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ AbcOccurrenceHeight Q e o d q k H

theorem abc_occurrence_range (w : rw_marked Q e o f M D P) : AbcOccurrenceRange Q e o := by
  refine ⟨?_,fun _ _ => abc_occurrence_weight w,fun _ _ _ => abc_occurrence_height w⟩
  intro n hn nn
  obtain ⟨t,least⟩ := abc_occurrence_minimum w hn nn
  refine ⟨t,least,fun _ => abc_occurrence_single w least,?_⟩
  rintro r u g h ⟨_,_,_,_,_,_,_,_,_,_,test⟩
  exact test t least.1 least.2.2.1

#print axioms AbcOccurrenceHeight
#print axioms abc_occurrence_height
#print axioms AbcOccurrenceRange
#print axioms abc_occurrence_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
