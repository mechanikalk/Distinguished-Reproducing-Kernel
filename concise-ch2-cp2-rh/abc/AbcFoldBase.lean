import AbcFoldPrefix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h : X}

/-- Divisibility by B tests simultaneous divisibility by all primes through h. -/
def AbcFoldBase (Q : X → X → Prop) (e o h B : X) : Prop :=
  rc_count Q e o B ∧ ∀ j, rc_count Q e o j →
    (CountDvd Q e o B j ↔ ∀ p, CountPrime Q e o p → Within Q e o p h → CountDvd Q e o p j)

/-- Taking the radical of the prefix product retains one copy of each
    prime. The common divisibility test determines its row uniquely. -/
theorem abc_fold_base (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ B, AbcFoldBase Q e o h B ∧ AbcFoldPrefix Q e o h B ∧
      ∀ b, AbcFoldBase Q e o h b → SameRow Q B b := by
  obtain ⟨F,hF,nF,old⟩ := abc_fold_prefix w hh
  obtain ⟨B,rad⟩ := abc_radical_exists w hF nF
  have base : AbcFoldBase Q e o h B := by
    refine ⟨rad.1,?_⟩
    intro j hj
    constructor
    · intro Bj p hp ph
      exact (rad.2 j hj).mp Bj p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp)
        ((old p hp).mpr ph)
    intro hits
    refine (rad.2 j hj).mpr ?_
    intro p hp np cover pF
    have prime := (count_image_prime w hp np).mpr cover
    exact hits p prime ((old p prime).mp pF)
  have BF := (base.2 F hF).mpr (fun p hp => (old p hp).mpr)
  have hits := (base.2 B base.1).mp (cd_self w base.1)
  refine ⟨B,base,⟨rad.1,((abc_radical_iff w hF nF).mp rad).2.1,?_⟩,?_⟩
  · intro p hp
    exact ⟨fun pB => (old p hp).mp (cd_trans w pB BF),hits p hp⟩
  intro b other
  exact cd_antisymm w
    ((base.2 b other.1).mpr ((other.2 b other.1).mp (cd_self w other.1)))
    ((other.2 B base.1).mpr hits)

#print axioms AbcFoldBase
#print axioms abc_fold_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
