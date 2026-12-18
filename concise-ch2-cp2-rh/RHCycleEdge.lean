import RHTelescope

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}

/-- The outgoing edge value h(A,B)/h(A,A). On a closed word every
    diagonal is used once per visit. The phase requires both entries live. -/
def CycleEdge (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (x : X) :=
  ∃ d a, hs_form Q e o sign A A d ∧ hs_form Q e o sign A B a ∧
    ¬ SameRow Q d o ∧ ¬ SameRow Q a o ∧ am_mul Q e o x d a

theorem cycle_edge_at (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A₁ A₁ d) (ab : hs_form Q e o sign A₁ A₂ a) :
    CycleEdge Q e o sign A₁ A₂ x ↔ ¬ SameRow Q d o ∧ ¬ SameRow Q a o ∧ am_mul Q e o x d a := by
  constructor
  · rintro ⟨_,_,aa',ab',nd,na,xd⟩
    have eq := hs_unique w aa' aa
    have eq' := hs_unique w ab' ab
    exact ⟨fun z => nd (am_trans eq z),fun z => na (am_trans eq' z),am_move w xd am_refl eq eq'⟩
  exact fun h => ⟨d,a,aa,ab,h⟩

theorem cycle_edge_exists (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A₁ A₁ d) (ab : hs_form Q e o sign A₁ A₂ a)
    (nd : ¬ SameRow Q d o) (na : ¬ SameRow Q a o) :
    ∃ x, CycleEdge Q e o sign A₁ A₂ x := by
  obtain ⟨x,xd⟩ := ap_divide w (hs_axis w aa) (hs_axis w ab) nd
  exact ⟨x,d,a,aa,ab,nd,na,xd⟩

theorem cycle_edge_domain (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A₁.1) (rb : Aligned Q e A₂.1) :
    (∃ x, CycleEdge Q e o sign A₁ A₂ x) ↔
      ¬ hs_form Q e o sign A₁ A₁ o ∧ ¬ hs_form Q e o sign A₁ A₂ o := by
  constructor
  · rintro ⟨_,_,_,aa,ab,nd,na,_⟩
    exact ⟨fun h => nd (hs_unique w aa h),fun h => na (hs_unique w ab h)⟩
  rintro ⟨na,nb⟩
  obtain ⟨_,aa⟩ := hs_total w sign ra ra A₁.2 A₁.2
  obtain ⟨_,ab⟩ := hs_total w sign ra rb A₁.2 A₂.2
  exact cycle_edge_exists w (A₁:=A₁) (A₂:=A₂) aa ab
    (fun h => na ((hs_zero w aa).mp h)) (fun h => nb ((hs_zero w ab).mp h))

theorem cycle_edge_live (w : rw_marked Q e o f M D P)
    (h : CycleEdge Q e o sign A₁ A₂ x) : Aligned Q e x ∧ ¬ SameRow Q x o := by
  obtain ⟨_,_,_,_,_,na,xd⟩ := h
  exact ⟨ad_axis w xd,fun z => na ((am_zero w xd).mpr (.inl z))⟩

theorem cycle_edge_single (w : rw_marked Q e o f M D P)
    (h : CycleEdge Q e o sign A₁ A₂ x) (g : CycleEdge Q e o sign A₁ A₂ y) :
    SameRow Q x y := by
  obtain ⟨_,_,aa,ab,nd,_,xd⟩ := h
  have yd := ((cycle_edge_at w aa ab).mp g).2.2
  have rd := hs_axis w aa
  exact (am_cancel w nd (aq_comm w xd rd) (aq_comm w yd rd)).mpr am_refl

theorem cycle_edge_reverse (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (one : R A₁ B₁) (two : R A₂ B₂)
    (h : CycleEdge Q e o sign A₁ A₂ x) :
    ∃ y, CycleEdge Q e o sign B₁ B₂ y ∧ am_star Q e o x y := by
  obtain ⟨d,a,aa,ab,nd,na,xd⟩ := h
  obtain ⟨y,ry,xy,_⟩ := am_star_total w (ad_axis w xd)
  obtain ⟨b,yd,_⟩ := am_total w ry d
  have st := ac_star_product w xy (hs_adjoint w aa aa) xd yd
  exact ⟨y,⟨d,b,(law one one d).mp aa,hs_swap w ((law one two a).mp ab) st,
    nd,fun z => na ((aq_star_zero w st).mp z),yd⟩,xy⟩

#print axioms CycleEdge
#print axioms cycle_edge_at
#print axioms cycle_edge_exists
#print axioms cycle_edge_domain
#print axioms cycle_edge_live
#print axioms cycle_edge_single
#print axioms cycle_edge_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
