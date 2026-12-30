import RHAutomorphyCycle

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
variable {A B C : X × X}

/-- Resolve a normalized entry at given form values. Only the diagonal
    must be nonzero. In particular this includes orthogonal pairs. -/
theorem gram_ratio_at (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A d) (ab : hs_form Q e o sign A B a) :
    OutgoingRatio Q e o (hs_form Q e o sign) A B x ↔
      ¬ SameRow Q d o ∧ am_mul Q e o x d a := by
  constructor
  · rintro ⟨_,_,aa',ab',nd,xd⟩
    have eq := hs_unique w aa' aa
    exact ⟨fun z => nd (am_trans eq z),am_move w xd am_refl eq (hs_unique w ab' ab)⟩
  exact fun h => ⟨d,a,aa,ab,h⟩

theorem gram_ratio_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) (na : ¬ hs_form Q e o sign A A o) :
    ∃ x, OutgoingRatio Q e o (hs_form Q e o sign) A B x := by
  obtain ⟨d,aa⟩ := hs_total w sign ra ra A.2 A.2
  obtain ⟨a,ab⟩ := hs_total w sign ra rb A.2 B.2
  have nd : ¬ SameRow Q d o := fun z => na ((hs_zero w aa).mp z)
  obtain ⟨x,xd⟩ := ap_divide w (hs_axis w aa) (hs_axis w ab) nd
  exact ⟨x,d,a,aa,ab,nd,xd⟩

theorem gram_ratio_single (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (g : OutgoingRatio Q e o (hs_form Q e o sign) A B y) :
    SameRow Q x y := by
  obtain ⟨_,_,aa,ab,nd,xd⟩ := h
  have yd := ((gram_ratio_at w aa ab).mp g).2
  have rd := hs_axis w aa
  exact (am_cancel w nd (aq_comm w xd rd) (aq_comm w yd rd)).mpr am_refl

theorem gram_ratio_pair (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (g : OutgoingRatio Q e o (hs_form Q e o sign) B A y)
    (xy : am_mul Q e o x y t) : GramCross Q e o sign A B B A t := by
  obtain ⟨d,a,aa,ab,nd,xd⟩ := h
  obtain ⟨c,b,bb,ba,nc,yc⟩ := g
  obtain ⟨l,dc,_⟩ := am_total w (hs_axis w aa) c
  obtain ⟨s,tl,_⟩ := am_total w (am_closed w xy (ad_axis w yc)) l
  exact ⟨a,b,d,c,ab,ba,aa,bb,s,l,aq_quad w xy dc xd yc tl,dc,aq_live w dc nd nc,tl⟩

theorem gram_ratio_cycle (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x) :
    CycleEdge Q e o sign A B x ↔ ¬ SameRow Q x o := by
  obtain ⟨d,a,aa,ab,nd,xd⟩ := h
  exact ⟨fun g => (cycle_edge_live w g).2,
    fun nx => ⟨d,a,aa,ab,nd,aq_live w xd nx nd,xd⟩⟩

#print axioms gram_ratio_at
#print axioms gram_ratio_total
#print axioms gram_ratio_single
#print axioms gram_ratio_pair
#print axioms gram_ratio_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
