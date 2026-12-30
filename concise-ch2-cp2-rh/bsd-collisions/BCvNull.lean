import BCvBase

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

/-- On a whole row the cleared zero test is ordinary divisibility. -/
theorem bcv_null (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : Whole Q e o x) : BVNull Q e o p x ↔ BPEven Q e o p x := by
  constructor
  · rintro ⟨d,b,k,hd,pd,hb,dx,pb⟩
    exact (bp_even_product w hp (.inl hd) hx dx ⟨b,hb,pb⟩).resolve_left
      (fun div => pd (bp_even_count w hp hd div))
  rintro ⟨b,hb,pb⟩
  exact ⟨e,b,x,count_one w,fun hit => bsp_avoid_unit w e p hp hit hit,hb,am_one_left,pb⟩

theorem bcv_decide (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : Whole Q e o x) : BVNull Q e o p x ∨ ¬ BVNull Q e o p x := by
  rcases bpo_decide w hp hx with yes|no
  · exact .inl ((bcv_null w hp hx).mpr yes)
  exact .inr (fun hit => no ((bcv_null w hp hx).mp hit))

#print axioms bcv_null
#print axioms bcv_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
