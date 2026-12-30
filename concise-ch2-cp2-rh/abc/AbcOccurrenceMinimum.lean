import AbcOccurrenceData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n t s : X}

/-- The positive common multiple of the occurring multiplicities
    which divides every other common multiple. -/
def AbcOccurrenceMinimum (Q : X → X → Prop) (e o n t : X) : Prop :=
  rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧
    ∀ s, rc_count Q e o s → AbcOccurrenceCover Q e o n s → CountDvd Q e o t s

/-- Keep the multiplicities at n while extending the divisor l.
    For a new multiplicity j and previous multiple b, the residual u
    satisfies j ∣ bd exactly when u ∣ d. Thus bu is the least extension. -/
theorem abc_occurrence_minimum (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ t, AbcOccurrenceMinimum Q e o n t := by
  let S := fun l => CountDvd Q e o l n →
    ∃ t, rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
      (∀ p j, CountPrime Q e o p → CountDvd Q e o p l →
        CountMultiplicity Q e o p n j → CountDvd Q e o j t) ∧
      ∀ s, rc_count Q e o s → AbcOccurrenceCover Q e o n s → CountDvd Q e o t s
  have build : S n := by
    refine count_prime_induction w hn nn S ?_ ?_
    · intro l le _
      refine ⟨e,count_one w,am_one_live w,?_,fun s hs _ => ⟨s,hs,am_one_left⟩⟩
      rintro p _ hp ⟨q,hq,pq⟩ _
      exact (hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl le)).1).elim
    intro p a l hp ha _ ih pa ln
    have al : CountDvd Q e o a l := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    obtain ⟨b,hb,nb,old,least⟩ := ih (cd_trans w al ln)
    have pn := cd_trans w (show CountDvd Q e o p l from ⟨a,ha,pa⟩) ln
    obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
    have hj := tally_output w (hit_weight w p) tj
    have nj := (multiplicity_support w hp tj).mp pn
    obtain ⟨u,hu,nu,test⟩ := abc_residual w hj nj hb
    obtain ⟨t,ht,bu⟩ := cd_mul w hb hu
    have jt := (test u t hu bu).mpr (cd_self w hu)
    refine ⟨t,ht,aq_live w bu nb nu,?_,?_⟩
    · intro q k hq ql tk
      rcases count_euclid w hq hp.1 ha pa ql with qp|qa
      · have pq := abc_prime_equal w hp hq qp
        have jk := tally_unique w (hit_weight w q) (multiplicity_move w tj pq) tk
        exact cd_move w jt jk am_refl
      exact cd_trans w (old q k hq qa tk) ⟨u,hu,bu⟩
    intro s hs cover
    obtain ⟨d,hd,bd⟩ := least s hs cover
    have ud := (test d s hd bd).mp (cover p j hp pn tj)
    exact abc_dvd_product w (cd_self w hb) ud bu bd
  exact build (cd_self w hn)

theorem abc_occurrence_single (w : rw_marked Q e o f M D P)
    (left : AbcOccurrenceMinimum Q e o n t) (right : AbcOccurrenceMinimum Q e o n s) :
    SameRow Q t s :=
  cd_antisymm w (left.2.2.2 s right.1 right.2.2.1) (right.2.2.2 t left.1 left.2.2.1)

#print axioms AbcOccurrenceMinimum
#print axioms abc_occurrence_minimum
#print axioms abc_occurrence_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
