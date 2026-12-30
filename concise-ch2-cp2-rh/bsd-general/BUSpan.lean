import BULine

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- What every closed reading containing the old family and x must see. -/
def BUSpan (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x y : X) : Prop :=
  ∀ H : X → Prop, BUClosed Q e o A B H → (∀ t, C t → H t) → H x → H y

theorem bu_seed : BUSpan Q e o A B C x x := fun _ _ _ hit => hit

theorem bu_old (pt : C y) : BUSpan Q e o A B C x y := fun _ _ incl _ => incl y pt

theorem bu_nested (xy : BUSpan Q e o A B C x y)
    (yz : BUSpan Q e o A B C y z) : BUSpan Q e o A B C x z :=
  fun H closed incl hit => yz H closed incl (xy H closed incl hit)

theorem bu_span (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x) :
    BUClosed Q e o A B (BUSpan Q e o A B C x) := by
  refine ⟨fun _ atY => atY _ (bu_live_closed w) old.1 pt,?_,?_⟩
  · intro y z atY yz H closed incl seed
    exact closed.2.1 y z (atY H closed incl seed) yz
  intro y z t atY atZ line H closed incl seed
  exact closed.2.2 y z t (atY H closed incl seed) (atZ H closed incl seed) line

/-- After adjoining x, each new y still admits a new z that cannot
    recover y together with the original family. -/
def BUFree (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∃ z, BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y

/-- Any actual new position in the span works at the same depth. -/
theorem bu_replace (free : BUFree Q e o A B C x)
    (xy : BUSpan Q e o A B C x y) (miss : ¬ C y) : BUFree Q e o A B C y :=
  ⟨miss,fun t yt => free.2 t (bu_nested xy yt)⟩

#print axioms BUSpan
#print axioms bu_seed
#print axioms bu_old
#print axioms bu_nested
#print axioms bu_span
#print axioms BUFree
#print axioms bu_replace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
