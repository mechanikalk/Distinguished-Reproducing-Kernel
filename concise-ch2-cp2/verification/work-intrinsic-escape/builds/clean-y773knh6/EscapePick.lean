import EscapeCut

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

theorem digit_rule (v : Nat → Ground) (n p : Nat) :
    (cone (side n p (v n)) ∧ chooseDigit v n p = 0) ∨
    (¬ cone (side n p (v n)) ∧ chooseDigit v n p = 3) :=
  move_rule (coneDec (side n p (v n)))

theorem digit_cap (v : Nat → Ground) (n p : Nat) : chooseDigit v n p ≤ 3 := by
  have cap (n : Nat) (P : Prop) (h : (P ∧ n=0) ∨ (¬P ∧ n=3)) : n ≤ 3 := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Nat.zero_le _
    exact Nat.le_refl _
  exact cap _ _ (digit_rule v n p)

#print axioms digit_rule
#print axioms digit_cap
end Escape
end Concise.FieldModel
