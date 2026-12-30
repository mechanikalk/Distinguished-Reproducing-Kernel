import ThermalPairedReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- One or more paired evaluations, allowing pointwise agreement
    of collections at each step. There is no retention clause, choice
    of initial collection, past or preferred count. -/
def PairPass (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' V' : X → Prop) : Prop :=
  ∀ R' : (X → Prop) → Prop,
    (∀ B', (∀ z, PairedOutputs Q e o K L U' z ↔ B' z) → R' B') →
    (∀ A' B', R' A' → (∀ z, PairedOutputs Q e o K L A' z ↔ B' z) → R' B') → R' V'

theorem thermal_pass_step {U' V' : X → Prop}
    (same : ∀ z, PairedOutputs Q e o K L U' z ↔ V' z) :
    PairPass Q e o K L U' V' :=
  fun _ first _ => first V' same

theorem thermal_pass_join {U' V' W' : X → Prop}
    (first : PairPass Q e o K L U' V') (more : PairPass Q e o K L V' W') :
    PairPass Q e o K L U' W' :=
  fun R' one next => more R' (fun B' => next V' B' (first R' one next)) next

theorem thermal_pass_predecessor {U' V' : X → Prop}
    (loop : PairPass Q e o K L U' U') (run : PairPass Q e o K L U' V') :
    ∃ W', PairPass Q e o K L U' W' ∧ ∀ z, PairedOutputs Q e o K L W' z ↔ V' z := by
  let R' := fun (B' : X → Prop) => ∃ W', PairPass Q e o K L U' W' ∧
    ∀ z, PairedOutputs Q e o K L W' z ↔ B' z
  suffices out : PairPass Q e o K L U' V' ∧ R' V' from out.2
  refine run (fun B' => PairPass Q e o K L U' B' ∧ R' B') ?_ ?_
  · exact fun _ same => ⟨thermal_pass_step same,U',loop,same⟩
  rintro A' B' ⟨prev,_⟩ same
  exact ⟨thermal_pass_join prev (thermal_pass_step same),A',prev,same⟩

theorem thermal_pass_fixed {U' V' : X → Prop}
    (fixed : ∀ z, PairedOutputs Q e o K L U' z ↔ U' z)
    (run : PairPass Q e o K L U' V') : ∀ z, V' z ↔ U' z := by
  refine run (fun A' => ∀ z, A' z ↔ U' z) ?_ ?_
  · exact fun _ same z => (same z).symm.trans (fixed z)
  intro A' B' old same z
  exact (same z).symm.trans (Iff.trans
    ⟨thermal_pair_map Q e o K L (fun y => (old y).mp) z,
     thermal_pair_map Q e o K L (fun y => (old y).mpr) z⟩ (fixed z))

#print axioms PairPass
#print axioms thermal_pass_step
#print axioms thermal_pass_join
#print axioms thermal_pass_predecessor
#print axioms thermal_pass_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
