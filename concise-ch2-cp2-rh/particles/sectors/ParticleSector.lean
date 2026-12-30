import ParticleRankReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- Closure under the two operations on sections. -/
def LinearFamily (Q : X → X → Prop) (e o : X) (𝒮 : (X → X → Prop) → Prop) : Prop :=
  (∀ a F', Aligned Q e a → 𝒮 F' → 𝒮 (SectionScale Q e o a F')) ∧
  (∀ F' G', 𝒮 F' → 𝒮 G' → 𝒮 (SectionAdd Q F' G'))

/-- Test all simultaneous comparison symmetries on a family
    of compact sections. No choice of frame or scaling order. -/
def SharedSpace (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  (∀ F', 𝒮 F' → SectionSpan Q e o (fun _ => True) K F') ∧ LinearFamily Q e o 𝒮 ∧
  (∀ F' G', 𝒮 F' → Equivalent F' G' → 𝒮 G') ∧
  ∀ R F' G', TableAction K R → TableAction L R → 𝒮 F' → SectionMove R F' G' → 𝒮 G'

/-- A family is live when some evaluation distinguishes
    its value from the blank row. -/
def LiveFamily (Q : X → X → Prop) (o : X) (𝒮 : (X → X → Prop) → Prop) : Prop :=
  ∃ F' x z, 𝒮 F' ∧ F' x z ∧ ¬ SameRow Q z o

/-- Minimality under inclusion among live invariant subspaces. -/
def SharedAtom (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  SharedSpace Q e o K L 𝒮 ∧ LiveFamily Q o 𝒮 ∧
  ∀ 𝒯, SharedSpace Q e o K L 𝒯 → LiveFamily Q o 𝒯 → (∀ F', 𝒯 F' → 𝒮 F') → ∀ F', 𝒮 F' → 𝒯 F'

/-- A different test on the same sections, using only scaling. -/
def PowerSpace (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (j : X) (F' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j

theorem particle_space_pull (space : SharedSpace Q e o K L 𝒮)
    (kr : TableAction K F') (lr : TableAction L F') (mem : 𝒮 G') :
    ∃ H', 𝒮 H' ∧ ∀ x y z, F' x y → (H' x z ↔ G' y z) := by
  obtain ⟨H',_,mv⟩ := section_image (B:=fun _ => True) (hs_action_reverse kr)
    (fun _ => Iff.rfl) (space.1 G' mem)
  exact ⟨H',space.2.2.2 _ _ _ (hs_action_reverse kr) (hs_action_reverse lr) mem mv,
    fun _ _ z xy => (mv xy z).symm⟩

#print axioms LinearFamily
#print axioms SharedSpace
#print axioms LiveFamily
#print axioms SharedAtom
#print axioms PowerSpace
#print axioms particle_space_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
