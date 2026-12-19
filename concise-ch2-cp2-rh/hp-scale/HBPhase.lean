import HBPositive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- Rotating the image of every reading by one turn preserves all
    pairings. Undo the turn in the reverse direction. Even the inverse
    test cannot distinguish this choice from the positive one. -/
theorem hb_rotate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (first : HBPositive Q e o T₁ T₂ c) (back : HBPositive Q e o T₂ T₁ d) :
    ∃ j x y, am_star Q e o i j ∧ am_mul Q e o i c x ∧ am_mul Q e o j d y ∧
      ¬ SameRow Q x c ∧ HBFit Q e T₁ T₂ (am_mul Q e o x) ∧
      HBFit Q e T₂ T₁ (am_mul Q e o y) ∧ am_mul Q e o x y e := by
  have ri := turn_axis w hi
  obtain ⟨j,rj,ij,ji,_⟩ := am_star_total w ri
  obtain ⟨neg,prod⟩ := turn_star w hi ij
  obtain ⟨k,cc,kr⟩ := (hb_square w one two first.1).mp first
  obtain ⟨l,dd,ls⟩ := (hb_square w two one back.1).mp back
  obtain ⟨x,ic,_⟩ := am_total w ri c
  obtain ⟨y,jd,_⟩ := am_total w rj d
  obtain ⟨u,jc,_⟩ := am_total w rj c
  obtain ⟨v,id',_⟩ := am_total w ri d
  have xu := ac_star_product w ij (ro_self w first.1.1) ic jc
  have yv := ac_star_product w ji (ro_self w back.1.1) jd id'
  have xx := aq_quad w prod cc ic jc am_one_left
  have yy := aq_quad w (aq_comm w prod rj) dd jd id' am_one_left
  refine ⟨j,x,y,ij,ic,jd,?_,hb_preserve w one two ⟨u,xu,xx⟩ kr,
    hb_preserve w two one ⟨v,yv,yy⟩ ls,
    aq_quad w prod (hb_inverse w one two first back) ic jd am_one_left⟩
  intro xc
  have ie := ho_cancel w first.1.2 (am_move w ic am_refl am_refl xc) am_one_left
  have je := am_star_congr w ij am_star_one ie
  exact ri_two_live w ((ag_rows w ie je am_refl).mp neg) am_refl

#print axioms hb_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
