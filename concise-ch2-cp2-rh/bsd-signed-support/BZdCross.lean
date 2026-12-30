import BZdLoss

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- The failure and the crossing have one orientation and one value d,
    set by the actual total before the supports are inspected. -/
def BZdCross (Q : X → X → Prop) (e o n m c x j d t u y l : X) (H : X → X → Prop) : Prop :=
  BOTotal Q e o H n x ∧ (SameRow Q j m ∨ IntrinsicSum Q m j o) ∧
    am_mul Q e o j x d ∧ (∃ b, am_mul Q e o n n b ∧ Smaller Q e o b d) ∧
    BZdFirst Q e o n j d t u y l H ∧ BZdMiddle Q e o n c x j t u y H ∧
    BZdLoss Q e o n x j t u y H

theorem bzd_cross (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (one : H e e) (hm : rc_count Q e o m)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (weight : BLWeight Q e o H n c) (full : BOTotal Q e o H n x) :
    ¬ BEBox Q e o m e n x ↔ ∃ j d t u y l, BZdCross Q e o n m c x j d t u y l H := by
  constructor
  · intro bad
    have hx := bo_signed w (bo_sum_data w data) full
    obtain ⟨j,d,b,side,jx,sq,high,_⟩ := bzb_sign w hm hn hx bad
    have hj : Whole Q e o j := side.elim
      (fun eq => .inl (count_move w hm (am_rev eq))) (fun neg => .inr ⟨m,hm,neg⟩)
    obtain ⟨a,ha,na,ba⟩ := high
    have hd := count_add w (count_mul w hn hn sq) ha ba
    obtain ⟨t,u,y,l,first⟩ := bzd_first w data hn nn hj hd full jx
    have mid := bzd_middle w data one hn nn ne weight full jx first
    exact ⟨j,d,t,u,y,l,full,side,jx,⟨b,sq,a,ha,na,ba⟩,first,mid,bzd_loss w data hn nn jx first mid⟩
  rintro ⟨j,d,t,u,y,l,_,side,jx,⟨b,sq,high⟩,_⟩ small
  have sign : SameRow Q j m ∨ IntrinsicSum Q j m o :=
    side.elim Or.inl (fun neg => .inr (an_swap w neg))
  exact read_no_back w high (byn_bound w sign small jx sq am_one_left)

#print axioms BZdCross
#print axioms bzd_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
