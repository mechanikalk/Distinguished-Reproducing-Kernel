import BCvNull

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

/-- Clear the product once. As the prime misses the clearing count,
    it must divide one of the two original signed factors. -/
theorem bcv_null_factors (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : Whole Q e o x) (hy : Whole Q e o y) (xy : am_mul Q e o x y z)
    (nz : BVNull Q e o p z) : BVNull Q e o p x ∨ BVNull Q e o p y := by
  have ev := (bcv_null w hp (whole_mul w hx hy xy)).mp nz
  rcases bp_even_product w hp hx hy xy ev with left|right
  · exact .inl ((bcv_null w hp hx).mpr left)
  exact .inr ((bcv_null w hp hy).mpr right)

/-- Distinct representatives in the grid have a cancellable difference. -/
theorem bcv_cancel_gap (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (ne : ¬ SameRow Q x y)
    (xg : IntrinsicSum Q x g y) (hh : Whole Q e o h)
    (gh : am_mul Q e o g h s) (ns : BVNull Q e o p s) : BVNull Q e o p h := by
  have hg := bpo_diff w (.inl hy) (.inl hx) (an_swap w xg)
  exact (bcv_null_factors w hp hg hh gh ns).resolve_left (fun ng =>
    ne (bv_unique w hp hx hy xp yp ⟨g,xg,ng⟩ (bv_equal w hp am_refl)))

#print axioms bcv_null_factors
#print axioms bcv_cancel_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
