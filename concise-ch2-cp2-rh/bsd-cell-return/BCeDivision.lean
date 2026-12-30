import BUlReturn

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

/-- Reduce both coordinates using their common denominator. The grid
    assigns the resulting pair one position up to equality of rows. -/
theorem bce_cell_test (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p m)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b) (t : X) :
    BVCell Q e o p x y t ∨ ¬ BVCell Q e o p x y t := by
  obtain ⟨r,hr,rp,xr⟩ := bv_reduce w hp hd pd ha dx
  obtain ⟨s,hs,sp,ys⟩ := bv_reduce w hp hd pd hb dy
  obtain ⟨j,_,_,_,grid,_⟩ := (bq_grid w hp.1 hp.2.1 pp).2 r s hr hs rp sp
  have cell : BVCell Q e o p x y j := ⟨r,s,grid,rp,sp,xr,ys⟩
  rcases hs_row_cases w j t with jt|diff
  · exact .inl (bv_cell_move w cell am_refl am_refl jt)
  exact .inr (fun other => diff (bv_cell_same w hp pp cell other))

#print axioms bce_cell_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
