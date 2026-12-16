import EscapeNum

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

theorem cast_add (n m : Nat) : num (n+m) = num n + num m := by
  induction m with
  | zero => exact (add0 _).symm
  | succ m ih =>
    change num (n+m) + 𝟙 = num n + (num m + 𝟙)
    rw [ih,addA]

theorem cast_mul (n m : Nat) : num (n*m) = num n * num m := by
  induction m with
  | zero => exact (mul_zero _).symm
  | succ m ih =>
    change num (n*m+n) = num n * (num m + 𝟙)
    rw [cast_add,ih,mulD,mul1]

theorem cast_one : num 1 = 𝟙 := zero_add _

def IsSquare (x : Ground) := ∃ z : Ground, z*z=x

theorem sq_prod {x : Ground} : IsSquare (x*x) := ⟨x,rfl⟩

theorem sq_one : IsSquare 𝟙 := ⟨𝟙,mul1 _⟩

theorem sq_zero : IsSquare 𝟘 := ⟨𝟘,mul_zero _⟩

theorem sq_add {x y : Ground} (a : IsSquare x) (b : IsSquare y) : IsSquare (x+y) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact Fld.pyth p q

theorem sq_mul {x y : Ground} (a : IsSquare x) (b : IsSquare y) : IsSquare (x*y) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨p*q,by fring⟩

theorem sq_cancel {x y : Ground} (a : IsSquare x) (b : IsSquare y) (g : x+y=𝟘) : x=𝟘 := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  rw [(Fld.aniso p q g).1,zero_mul]

theorem sq_inv {x : Ground} (a : IsSquare x) (nz : x≠𝟘) : IsSquare (Fld.inv x) := by
  apply Eq.mp (congrArg IsSquare (show x * (Fld.inv x * Fld.inv x) = Fld.inv x by
    rw [← mulA,mulI nz,one_mul]))
  exact sq_mul a sq_prod

theorem sq_num (n : Nat) : IsSquare (num n) := by
  induction n with
  | zero => exact sq_zero
  | succ _ ih => exact sq_add ih sq_one

theorem cast_pos {n : Nat} (h : 0<n) : num n ≠ 𝟘 := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ m =>
    intro g
    exact Fld.one_ne_zero (sq_cancel sq_one (sq_num m) ((addC _ _).trans g))

theorem nat_ratio {x : Ground} {a b : Nat} (hb : 0<b) (h : num b*x=num a) : IsSquare x := by
  have eq := inv_cancel (mulI (cast_pos hb)) x
  rw [h] at eq
  exact eq ▸ sq_mul (sq_inv (sq_num b) (cast_pos hb)) (sq_num a)

#print axioms cast_add
#print axioms cast_mul
#print axioms cast_one
#print axioms IsSquare
#print axioms sq_prod
#print axioms sq_one
#print axioms sq_zero
#print axioms sq_add
#print axioms sq_mul
#print axioms sq_cancel
#print axioms sq_inv
#print axioms sq_num
#print axioms cast_pos
#print axioms nat_ratio
end Escape
end Concise.FieldModel
