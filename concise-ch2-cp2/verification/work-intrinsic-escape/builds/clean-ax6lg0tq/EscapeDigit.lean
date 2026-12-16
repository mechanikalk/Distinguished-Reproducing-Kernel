import EscapeApart
import EscapePick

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

theorem diagonal_at (C : Ground → Prop)
    (transfer : ∀ {x}, IsSquare x → C x)
    (opposed : ∀ {x y}, C x → C y → x+y = 𝟘 → x = 𝟘)
    (chooseDigit : (Nat → Ground) → Nat → Nat → Nat)
    (digit_rule : ∀ (v : Nat → Ground) n p, (C (side n p (v n)) ∧ chooseDigit v n p = 0) ∨
      (¬ C (side n p (v n)) ∧ chooseDigit v n p = 3))
    (digit_cap : ∀ v n p, chooseDigit v n p ≤ 3) (v : Nat → Ground) (n : Nat)
    {m : Nat} (later : n+1 ≤ m) (large : 4*(den (n+1)*den (n+1)) < m+1)
    {y : Ground} (ys : IsSquare y)
    (h : (v n + -sample (chooseDigit v) m)*(v n + -sample (chooseDigit v) m) + y =
      (𝟙+𝟙+𝟙+𝟙) * Fld.inv (num (m+1))) : False := by
  have t := nested (chooseDigit v) (digit_cap v) later
  unfold offset at t
  rw [left_step,cast_add] at t
  obtain ⟨low,high⟩ := squeeze large ys h
  exact apart_step C transfer opposed (v n) (sample (chooseDigit v) m) (num (den (n+1)))
    (num (4*leftEnd (chooseDigit v) n)) _ (digit_rule v n _) t low high

theorem diagonal_step (v : Nat → Ground) (n : Nat)
    {m : Nat} (later : n+1 ≤ m) (large : 4*(den (n+1)*den (n+1)) < m+1)
    {y : Ground} (ys : IsSquare y)
    (h : (v n + -sample (chooseDigit v) m)*(v n + -sample (chooseDigit v) m) + y =
      (𝟙+𝟙+𝟙+𝟙) * Fld.inv (num (m+1))) : False :=
  diagonal_at cone square_cone cone_cancel chooseDigit digit_rule digit_cap v n later large ys h

#print axioms diagonal_at
#print axioms diagonal_step
end Escape
end Concise.FieldModel
