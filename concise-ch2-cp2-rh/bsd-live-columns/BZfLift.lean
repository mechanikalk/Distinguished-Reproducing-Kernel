import BZfStride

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

/-- The masked case agrees exactly. Otherwise the same two signed
    coefficients are used at every spacing through the prime column. -/
def BZfInitial (Q : X → X → Prop) (e o p : X) (F G : X → X → Prop) : Prop :=
  BOAgree Q e o F G ∨ ∃ a, Box Q e o a p ∧ BEFilter Q e o p a F G

theorem bzf_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (initial : BZfInitial Q e o p F G) (path : BZfStride Q e o p G i H) :
    BOData Q e o H ∧ ∃ U, BZfStride Q e o p F i U ∧ BOData Q e o U ∧ BZfInitial Q e o p U H := by
  refine path (fun d S => BOData Q e o S ∧ ∃ R, BZfStride Q e o p F d R ∧
    BOData Q e o R ∧ BZfInitial Q e o p R S) ?_ ?_
  · exact fun _ ao => ⟨out,F,bzf_begin ao,data,initial⟩
  rintro d b S ⟨s,R,old,r,eq⟩ db
  refine ⟨bk_stride w s hp.1 hp.2.1,_,bzf_more old db,bk_stride w r hp.1 hp.2.1,?_⟩
  rcases eq with same|⟨a,box,rel⟩
  · exact .inl (be_scan_outer w s hp.1 hp.2.1 same)
  exact .inr ⟨a,box,be_square_lift w r s hp.1 hp.2.1 (bx_box_axis w box) rel⟩

theorem bzf_lift_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (path : BZfStride Q e o p G i H) :
    BOData Q e o H ∧ ∃ U, BZfStride Q e o p F i U ∧ BOData Q e o U ∧ BSpDiff Q e o p U H := by
  refine path (fun d S => BOData Q e o S ∧ ∃ R, BZfStride Q e o p F d R ∧
    BOData Q e o R ∧ BSpDiff Q e o p R S) ?_ ?_
  · exact fun _ ao => ⟨out,F,bzf_begin ao,data,rel⟩
  rintro d b S ⟨s,R,old,r,diff⟩ db
  exact ⟨bk_stride w s hp.1 hp.2.1,_,bzf_more old db,bk_stride w r hp.1 hp.2.1,
    bze_shift w r s hp diff⟩

#print axioms BZfInitial
#print axioms bzf_lift
#print axioms bzf_lift_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
