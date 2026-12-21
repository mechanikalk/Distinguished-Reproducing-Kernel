import BranchReachPad

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A stage within a count has a recovered complementary count. -/
theorem branch_reach_distance (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    ∀ h i, rc_count Q e o h → within h i → ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a i h := by
  intro within
  intro h i hh hi
  obtain ⟨a,ha,ia|da⟩ := rc_distance w hi.1 hh
  · exact ⟨a,ha,an_swap w ia⟩
  rcases rc_cases ha with z|⟨p,hp,pa⟩
  · exact ⟨a,ha,an_swap w ((rc_add_zero w z).mpr (am_rev ((rc_add_zero w z).mp da)))⟩
  exact (hi.2 ((roc_gap w hh hi.1).mpr ⟨a,ha,roc_live w hp pa,da⟩)).elim

#print axioms branch_reach_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
