import NativeIncidenceHeightEntry

/- Ask only about symmetries preserving the output labels of one table.
   Different representatives of an incidence row remain interchangeable. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

def CentralMotion (K : X → X → X → Prop) (D : X → X → Prop) :=
  Transport K D ∧ ∀ M, Transport K M → ∀ {x u v a b},
    D x u → M x v → M u a → D v b → SameRow (Links K) a b

def SquaresTo (K : X → X → X → Prop) (D H : X → X → Prop) :=
  ∀ ⦃x y z w⦄, D x y → D y z → H x w → SameRow (Links K) z w

def CentreRoots (K : X → X → X → Prop) :=
  ∀ H, CentralMotion K H → SquaresTo K H Eq →
    ∃ D, CentralMotion K D ∧ SquaresTo K D H

#print axioms CentralMotion
#print axioms SquaresTo
#print axioms CentreRoots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
