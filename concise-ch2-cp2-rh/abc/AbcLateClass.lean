import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f V B : X}

def AbcLateClass (Q : X → X → Prop) (e o V B : X) : Prop :=
  ∀ p, CountPrime Q e o p → CountDvd Q e o p B → CongruentCount Q e o V p e

/-- Test each new prime by divisibility of its predecessor. The
    resulting congruence covers divisors with arbitrary multiplicities. -/
theorem abc_late_class (w : rw_marked Q e o f M D P)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) :
    (AbcLateClass Q e o V B ∨ ¬ AbcLateClass Q e o V B) ∧
    (AbcLateClass Q e o V B ↔ ∀ a, rc_count Q e o a → CountDvd Q e o a B →
      CongruentCount Q e o V a e) := by
  constructor
  · refine count_prime_induction w hB nB (fun a =>
      AbcLateClass Q e o V a ∨ ¬ AbcLateClass Q e o V a) ?_ ?_
    · intro a ae
      left
      rintro p hp ⟨q,hq,pq⟩
      exact (hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl ae)).1).elim
    intro p a b hp ha _ ih pa
    have pb : CountDvd Q e o p b := ⟨a,ha,pa⟩
    have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    rcases ih with old|no
    · obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
      rcases cd_decide w hV hm with ⟨i,hi,Vi⟩|miss
      · left
        intro q hq qb
        rcases count_euclid w hq hp.1 ha pa qb with qp|qa
        · have mq := (ag_rows w am_refl am_refl (abc_prime_equal w hp hq qp)).mp me
          exact residue_symm (residue_add_multiple w (count_one w) hV nV hi Vi (an_swap w mq))
        exact old q hq qa
      exact .inr (fun hit => miss (residue_gap_dvd w hV hm (an_swap w me)
        (residue_symm (hit p hp pb))))
    exact .inr (fun hit => no (fun q hq qa => hit q hq (cd_trans w qa ab)))
  refine ⟨?_,fun all p hp pB => all p hp.1 pB⟩
  intro hit a
  refine abc_fresh_divisors w nB hV nV ?_
  intro p hp pB
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  exact ⟨m,hm,me,residue_gap_dvd w hV hm (an_swap w me) (residue_symm (hit p hp pB))⟩

#print axioms AbcLateClass
#print axioms abc_late_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
