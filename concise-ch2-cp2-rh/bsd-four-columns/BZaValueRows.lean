import BZaValueBase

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The signed value uses just the residue of the computed label. -/
theorem bza_cell_eq (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (hi : rc_count Q e o i)
    (ha₁ : Whole Q e o a₁) (hb₁ : Whole Q e o b₁)
    (hc₁ : Whole Q e o c₁) (hd₁ : Whole Q e o d₁) (hj : rc_count Q e o j)
    (aa : BVAt Q e o p a a₁) (bb : BVAt Q e o p b b₁)
    (cc : BVAt Q e o p c c₁) (dd : BVAt Q e o p d d₁) (ij : BVAt Q e o p i j)
    (left : BZaCell Q e o p a b c d i x) (right : BZaCell Q e o p a₁ b₁ c₁ d₁ j y) :
    SameRow Q x y := by
  obtain ⟨_,first,sign⟩ := left
  obtain ⟨_,last,other⟩ := right
  exact bza_sign_eq w hp (bza_eval_whole w ha hb hc hd hi first)
    (bza_eval_whole w ha₁ hb₁ hc₁ hd₁ hj last)
    (bza_eval_at w hp ha₁ hb₁ hc₁ hj aa bb cc dd ij first last) sign other

theorem bza_cell_box (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c)
    (hd : Whole Q e o d) (hi : rc_count Q e o i)
    (read : BZaCell Q e o p a b c d i v) : Box Q e o v e := by
  obtain ⟨_,at_i,sign⟩ := read
  exact ((bza_sign w hp (bza_eval_whole w ha hb hc hd hi at_i)).2 v sign).2

theorem bza_value (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hi : rc_count Q e o i) :
    BZaRows Q e o p (fun a b c d => BZaCell Q e o p a b c d i) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d ha hb hc hd
    obtain ⟨t,read⟩ := bza_eval w ha hb hc hd hi
    obtain ⟨v,sign⟩ := (bza_sign w hp (bza_eval_whole w ha hb hc hd hi read)).1
    exact ⟨v,t,read,sign⟩
  · rintro a b c d v ha hb hc hd ⟨_,read,sign⟩
    exact ((bza_sign w hp (bza_eval_whole w ha hb hc hd hi read)).2 v sign).1
  intro _ _ _ _ _ _ _ _ _ _ ha hb hc hd hA hB hC hD aa bb cc dd
  exact bza_cell_eq w hp ha hb hc hd hi hA hB hC hD hi aa bb cc dd (bv_equal w hp am_refl)

theorem bza_cells (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d) :
    BYzData Q e o (BZaCell Q e o p a b c d) := by
  refine ⟨fun _ hi => (bza_value w hp hi).1 a b c d ha hb hc hd,
    fun _ v hi => (bza_value w hp hi).2.1 a b c d v ha hb hc hd,?_⟩
  intro i j _ _ hi ij
  exact bza_cell_eq w hp ha hb hc hd hi ha hb hc hd (count_move w hi ij)
    (bv_equal w hp am_refl) (bv_equal w hp am_refl)
    (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp (am_rev ij))

#print axioms bza_cell_eq
#print axioms bza_cell_box
#print axioms bza_value
#print axioms bza_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
