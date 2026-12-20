import ThermalDirectionReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop} {a y : X}

/-- A common label with a positive reading rules out every generator
    of a projection link. In that case the second row cannot move. -/
theorem thermal_common_static (ret : DirectionalEntryReturn Q)
    (common : ∀ i, Contact.A Q i a) (hit : Q a y) :
    ∀ x k d b, ActiveLink Q x k d b → Contact.Row Q k b := by
  intro x k d b link t
  apply link (fun _ j => Q j t)
  intro e _ f i fi silent
  have proper : ¬ (∀ j, Contact.A Q j i) := fun all => silent i (all e) fi
  exact False.elim (thermal_direction_origin ret fi proper common y hit)

/-- No specified test and no chosen label. It suffices that the
    projection links do not all preserve the second row. -/
theorem thermal_moving_iff :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    (∃ x y, Q x y) ∧ DirectionalEntryReturn Q ∧
      ¬ (∀ x k d b, ActiveLink Q x k d b → Contact.Row Q k b) := by
  constructor
  · intro original
    refine ⟨original.1,(thermal_direction_iff.mp original).2,?_⟩
    intro static
    obtain ⟨k,t,hit⟩ := original.1
    obtain ⟨b,d,_,blank,left,_⟩ := (original.2 k k t).mp hit
    exact blank t ((static k k d b left t).mp hit)
  rintro ⟨⟨k,t,hit⟩,ret,moves⟩
  refine thermal_direction_iff.mpr ⟨⟨k,t,hit,?_⟩,ret⟩
  intro common
  obtain ⟨b,_,_,all,left,_⟩ := (ret k k t).mp hit
  exact moves (thermal_common_static ret all ((thermal_link_at_common common left).mp hit))

/-- An equivalent witness uses one change in a reading under a link.
    The label that moves need not be specified in the return law. -/
theorem thermal_moving_split :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    (∃ x k d b t, ActiveLink Q x k d b ∧ Q k t ∧ ¬ Q b t) ∧ DirectionalEntryReturn Q := by
  constructor
  · intro original
    obtain ⟨k,t,hit⟩ := original.1
    obtain ⟨b,d,_,blank,left,_⟩ := (original.2 k k t).mp hit
    exact ⟨⟨k,k,d,b,t,left,hit,blank t⟩,(thermal_direction_iff.mp original).2⟩
  rintro ⟨⟨x,k,d,b,t,left,hit,miss⟩,ret⟩
  exact thermal_moving_iff.mpr ⟨⟨k,t,hit⟩,ret,fun static => miss ((static x k d b left t).mp hit)⟩

#print axioms thermal_common_static
#print axioms thermal_moving_iff
#print axioms thermal_moving_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
