import AbcSpacingLaws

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

/-- If p occurs j times, removing one occurrence gives the same x
    each time. The contribution of that prime is the sum of j copies. -/
def AbcOccurrenceStep (Q : X → X → Prop) (e o n d : X) : Prop :=
  ∃ p j x, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧
    rc_count Q e o x ∧ am_mul Q e o p x n ∧ am_mul Q e o j x d

/-- The least family containing the contributions and zero and closed
    under count multiples and differences that stay in the counts. -/
def AbcOccurrenceMotion (Q : X → X → Prop) (e o n d : X) : Prop :=
  rc_count Q e o d ∧ ∀ G : X → Prop, G o →
    (∀ v, AbcOccurrenceStep Q e o n v → G v) →
    (∀ i j h, G i → G h → rc_count Q e o j → IntrinsicSum Q i j h → G j) →
    (∀ i j h, G i → rc_count Q e o j → am_mul Q e o i j h → G h) → G d

/-- Each removal leaves at least the repeated part. The common
    divisibility passes through the two closure rules. -/
theorem abc_occurrence_forced (w : rw_marked Q e o f M D P)
    (rad : AbcRadical Q e o n r) (hu : rc_count Q e o u)
    (ru : am_mul Q e o r u n) (move : AbcOccurrenceMotion Q e o n d) :
    CountDvd Q e o u d := by
  refine move.2 (CountDvd Q e o u) ⟨o,rc_null am_refl,am_zero_right w (cd_axis w hu)⟩ ?_ ?_ ?_
  · rintro v ⟨p,j,x,hp,jm,hx,px,jx⟩
    have pn : CountDvd Q e o p n := ⟨x,hx,px⟩
    obtain ⟨a,ha,pa⟩ := (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp) pn
    obtain ⟨b,_,au⟩ := cd_mul w ha hu
    obtain ⟨t,_,pb⟩ := cd_mul w hp.1 (count_mul w ha hu au)
    have xb := (am_cancel w hp.2.1 px pb).mpr (am_assoc w pa au ru pb)
    have ux : CountDvd Q e o u x := ⟨a,ha,
      am_move w (aq_comm w au (cd_axis w hu)) am_refl am_refl (am_rev xb)⟩
    exact cd_trans w ux ⟨j,tally_output w (hit_weight w p) jm,aq_comm w jx (cd_axis w hx)⟩
  · exact fun _ _ _ ui uh hj ij => cd_diff w hu hj ui uh ij
  exact fun _ _ _ ui hj ij => cd_trans w ui ⟨_,hj,ij⟩

#print axioms AbcOccurrenceStep
#print axioms AbcOccurrenceMotion
#print axioms abc_occurrence_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
