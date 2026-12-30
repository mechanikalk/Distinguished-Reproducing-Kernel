import BInStack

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The two possible orders of a full and a proper pass agree.
    Subtract the same full row after summing the identity F + TF = DF. -/
theorem bin_commute (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOAgree Q e o (BInPass Q e o (BODiv Q e o F)) (BODiv Q e o (BInPass Q e o F)) := by
  intro n a b hn nn left right
  have full := bo_repeat_data w data
  obtain ⟨x,old⟩ := full.1 n hn nn
  obtain ⟨z,total⟩ := (bo_repeat_data w full).1 n hn nn
  have ax := bin_add w full hn nn old left total
  have bx := bsp_diff_scan (F:=BODiv Q e o F) w (bin_data w data) data
    (fun _ _ _ _ hm nm last rest first => bin_add w data hm nm first rest last) total right old
  exact (an_group w).cancel ax bx am_refl

#print axioms bin_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
