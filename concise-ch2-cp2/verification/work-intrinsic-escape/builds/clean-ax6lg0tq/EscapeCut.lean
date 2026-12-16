import EscapeNarrow
import EscapeSpeed

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

/- The decision tests membership of the signed displacement from
   the midpoint in the recursive cone. No linear order is required. -/
noncomputable def side (n p : Nat) (x : Ground) :=
  num (den (n+1))*x + -num (4*p) + -(𝟙+𝟙)

def moveDigit {P : Prop} : Decidable P → Nat
  | .isTrue _ => 0
  | .isFalse _ => 3

theorem move_rule {P : Prop} (d : Decidable P) :
    (P ∧ moveDigit d=0) ∨ (¬ P ∧ moveDigit d=3) := by
  cases d with
  | isTrue h => exact .inl ⟨h,rfl⟩
  | isFalse h => exact .inr ⟨h,rfl⟩

noncomputable def chooseDigit (v : Nat → Ground) (n p : Nat) : Nat :=
  moveDigit (coneDec (side n p (v n)))

#print axioms side
#print axioms moveDigit
#print axioms move_rule
#print axioms chooseDigit
end Escape
end Concise.FieldModel
