import EscapeSquares
import EscapeConeBase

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

theorem cast_four : num 4 = 𝟙+𝟙+𝟙+𝟙 := by
  change num 1+𝟙+𝟙+𝟙 = _
  rw [cast_one]

theorem square_cone {x : Ground} (s : IsSquare x) : cone x := by
  obtain ⟨a,rfl⟩ := s
  exact cone_square _

theorem strict_add {x y : Ground} (h : IsSquare x ∧ x≠𝟘) (g : IsSquare y) :
    IsSquare (x+y) ∧ x+y≠𝟘 :=
  ⟨sq_add h.1 g,fun eq => h.2 (sq_cancel h.1 g eq)⟩

theorem strict_cancel {x y : Ground} (h : IsSquare (x*y) ∧ x*y≠𝟘)
    (g : IsSquare x) (p : x≠𝟘) : IsSquare y ∧ y≠𝟘 := by
  have v := sq_mul (sq_inv g p) h.1
  rw [inv_cancel (mulI p)] at v
  exact ⟨v,fun eq => h.2 ((congrArg (fun z => x*z) eq).trans (mul_zero _))⟩

theorem strict_gap {a b : Nat} (l : a<b) :
    IsSquare (num b + -num a) ∧ num b + -num a≠𝟘 := by
  have eq : num b + -num a = num (b-a) := by
    apply add_cancel (a:=num a)
    rw [← cast_add a (b-a),Rational.N.add_sub_of_le (Nat.le_of_lt l)]
    fring
  rw [eq]
  exact ⟨sq_num _,cast_pos (Rational.N.sub_pos_of_lt l)⟩

theorem one_plus {y : Ground} (h : IsSquare (𝟙 + -(y*y)) ∧ 𝟙 + -(y*y) ≠ 𝟘) :
    IsSquare (𝟙 + y) ∧ 𝟙+y≠𝟘 := by
  have t := strict_add h (sq_prod (x:=𝟙 + y))
  rw [show (𝟙 + -(y*y)) + (𝟙+y)*(𝟙+y) = num 2 * (𝟙+y) by
    change _ = (num 1+𝟙) * (𝟙+y)
    rw [cast_one]
    fring] at t
  exact strict_cancel t (sq_num 2) (cast_pos (Nat.succ_pos _))

theorem narrow {x y : Ground} {k m : Nat} (p : 4*k < m)
    (ys : IsSquare y) (g : x+y = (𝟙+𝟙+𝟙+𝟙)*Fld.inv (num m)) :
    IsSquare (𝟙 + -(num k*x)) ∧ 𝟙 + -(num k*x) ≠ 𝟘 := by
  have nz := cast_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) p)
  have bound : num m * (x+y) = num 4 := by
    rw [g,cast_four,mul_left_comm,mulI nz,mul1]
  have l : num m * (𝟙 + -(num k*x)) =
      (num m + -num (4*k)) + num m*num k*y := by
    rw [cast_mul 4,← bound]
    fring
  apply strict_cancel (x:=num m) _ (sq_num m) nz
  rw [l]
  exact strict_add (strict_gap p) (sq_mul (sq_mul (sq_num m) (sq_num k)) ys)

theorem squeeze {x y : Ground} {d m : Nat} (p : 4*(d*d) < m)
    (ys : IsSquare y) (g : x*x+y = (𝟙+𝟙+𝟙+𝟙)*Fld.inv (num m)) :
    (IsSquare (𝟙 + num d*x) ∧ 𝟙 + num d*x ≠ 𝟘) ∧
      (IsSquare (𝟙 + -(num d*x)) ∧ 𝟙 + -(num d*x) ≠ 𝟘) := by
  have h := narrow p ys g
  rw [cast_mul d,show num d*num d*(x*x) = num d*x*(num d*x) by fring] at h
  refine ⟨one_plus h, one_plus ?_⟩
  rw [show -(num d*x) * -(num d*x) = num d*x*(num d*x) by fring]
  exact h

#print axioms cast_four
#print axioms square_cone
#print axioms strict_add
#print axioms strict_cancel
#print axioms strict_gap
#print axioms one_plus
#print axioms narrow
#print axioms squeeze
end Escape
end Concise.FieldModel
