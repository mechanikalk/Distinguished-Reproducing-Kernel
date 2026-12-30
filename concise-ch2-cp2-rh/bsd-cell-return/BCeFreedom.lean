import BCeTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A position outside a span rules out the absence of a live seed.
    At the last step the strict descent supplies a replacement seed
    whose span excludes the original position. This rules out failure
    of independence without testing the recorded ordinates. -/
theorem bce_freedom (trial : BCeTrial Q e o A B i C F) :
    ¬ ¬ BUIndependent Q e o A B i := by
  refine (trial (fun j H _ =>
    (∀ a, ¬ H a → ¬ ¬ BUChain Q e o A B j H) ∧
    ¬ ¬ BUIndependent Q e o A B j) ?_ ?_).2
  · intro j jo
    exact ⟨fun _ _ no => no (bu_begin jo),fun no => no ⟨_,bu_begin jo⟩⟩
  rintro j k H U x y ⟨prior,_⟩ jk free
  constructor
  · intro a out no
    refine prior x free.1 (fun path => out ?_)
    intro _ closed _ seed
    exact (no (bu_more path jk (closed.1 x seed) free)).elim
  intro no
  obtain ⟨z,xz,miss,back⟩ := free.2 x bu_seed free.1
  refine prior x free.1 (fun path => back ?_)
  intro _ closed _ seed
  exact (no ⟨_,bu_more path jk (closed.1 z seed) (bu_replace free xz miss)⟩).elim

#print axioms bce_freedom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
