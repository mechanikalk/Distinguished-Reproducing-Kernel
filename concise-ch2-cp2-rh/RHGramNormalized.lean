import RHGramLoop
import RHGramExpansion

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

/-- Determinant of the signed Gram columns divided separately by their
    diagonal entries. A zero determinant is allowed. -/
def GramNormalized (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) (d : X) :=
  ∃ x u y z v t,
    OutgoingRatio Q e o (hs_form Q e o sign) A B x ∧
    OutgoingRatio Q e o (hs_form Q e o sign) A C u ∧
    OutgoingRatio Q e o (hs_form Q e o sign) B A y ∧
    OutgoingRatio Q e o (hs_form Q e o sign) B C z ∧
    OutgoingRatio Q e o (hs_form Q e o sign) C A v ∧
    OutgoingRatio Q e o (hs_form Q e o sign) C B t ∧
    hp_det Q e o (e,x,u) (y,e,z) (v,t,e) d

theorem gram_entry_axis (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x) : Aligned Q e x := by
  obtain ⟨_,_,_,_,_,xd⟩ := h
  exact ad_axis w xd

theorem gram_normalized_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) (rc : Aligned Q e C.1)
    (na : ¬ hs_form Q e o sign A A o) (nb : ¬ hs_form Q e o sign B B o)
    (nc : ¬ hs_form Q e o sign C C o) :
    ∃ d, GramNormalized Q e o sign A B C d := by
  obtain ⟨x,ab⟩ := gram_ratio_total (B:=B) w sign ra rb na
  obtain ⟨u,ac⟩ := gram_ratio_total (B:=C) w sign ra rc na
  obtain ⟨y,ba⟩ := gram_ratio_total (B:=A) w sign rb ra nb
  obtain ⟨z,bc⟩ := gram_ratio_total (B:=C) w sign rb rc nb
  obtain ⟨v,ca⟩ := gram_ratio_total (B:=A) w sign rc ra nc
  obtain ⟨t,cb⟩ := gram_ratio_total (B:=B) w sign rc rb nc
  have ha : hp_axes Q e (e,x,u) := ⟨am_unit,gram_entry_axis w ab,gram_entry_axis w ac⟩
  have hb : hp_axes Q e (y,e,z) := ⟨gram_entry_axis w ba,am_unit,gram_entry_axis w bc⟩
  have hc : hp_axes Q e (v,t,e) := ⟨gram_entry_axis w ca,gram_entry_axis w cb,am_unit⟩
  obtain ⟨d,det⟩ := hp_det_total w ha hb hc
  exact ⟨d,x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩

variable {U V W : X × X × X}

/-- Relate the column calculation to the raw determinant. The denominator
    is precisely the product of the three signed diagonal values. -/
theorem gram_normalized_at (w : rw_marked Q e o f M D P)
    (first : hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 A.1 A.2 U)
    (second : hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 B.1 B.2 V)
    (third : hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 C.1 C.2 W)
    (uv : am_mul Q e o U.1 V.2.1 i) (iw : am_mul Q e o i W.2.2 j)
    (det : hp_det Q e o U V W r) :
    GramNormalized Q e o sign A B C d ↔ ¬ SameRow Q j o ∧ am_mul Q e o j d r := by
  have scale {p : X} (h : GramNormalized Q e o sign A B C p) :
      ¬ SameRow Q j o ∧ am_mul Q e o j p r := by
    obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,vol⟩ := h
    have ax := (gram_ratio_at (A:=A) (B:=B) w first.1 first.2.1).mp ab
    have au := (gram_ratio_at (A:=A) (B:=C) w first.1 first.2.2).mp ac
    have by' := (gram_ratio_at (A:=B) (B:=A) w second.2.1 second.1).mp ba
    have bz := (gram_ratio_at (A:=B) (B:=C) w second.2.1 second.2.2).mp bc
    have cv := (gram_ratio_at (A:=C) (B:=A) w third.2.2 third.1).mp ca
    have ct := (gram_ratio_at (A:=C) (B:=B) w third.2.2 third.2.1).mp cb
    have a := hs_axis w first.1
    have b := hs_axis w second.2.1
    have c := hs_axis w third.2.2
    have colA : hp_smul Q e o U.1 (e,x,u) U :=
      ⟨am_one_right w a,aq_comm w ax.2 a,aq_comm w au.2 a⟩
    have colB : hp_smul Q e o V.2.1 (y,e,z) V :=
      ⟨aq_comm w by'.2 b,am_one_right w b,aq_comm w bz.2 b⟩
    have colC : hp_smul Q e o W.2.2 (v,t,e) W :=
      ⟨aq_comm w cv.2 c,aq_comm w ct.2 c,am_one_right w c⟩
    obtain ⟨_,raw,jp⟩ := gram_det_scale w vol colA colB colC uv iw
    exact ⟨aq_live w iw (aq_live w uv ax.1 by'.1) cv.1,
      am_move w jp am_refl am_refl (hp_det_unique w raw det)⟩
  refine ⟨scale,?_⟩
  rintro ⟨nj,jd⟩
  have ni : ¬ SameRow Q i o := fun h => nj ((am_zero w iw).mpr (.inl h))
  have na : ¬ hs_form Q e o sign A A o := fun z =>
    ni ((am_zero w uv).mpr (.inl (hs_unique w first.1 z)))
  have nb : ¬ hs_form Q e o sign B B o := fun z =>
    ni ((am_zero w uv).mpr (.inr (hs_unique w second.2.1 z)))
  have nc : ¬ hs_form Q e o sign C C o := fun z =>
    nj ((am_zero w iw).mpr (.inr (hs_unique w third.2.2 z)))
  obtain ⟨p,h⟩ := gram_normalized_total w sign (hs_args w first.1).1
    (hs_args w second.2.1).1 (hs_args w third.2.2).1 na nb nc
  have eq := (am_cancel w nj (scale h).2 jd).mpr am_refl
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,hf,hg,hh,T,fg,ht⟩ := h
  exact ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,hf,hg,hh,T,fg,hp_dot_move w ht eq⟩

#print axioms GramNormalized
#print axioms gram_entry_axis
#print axioms gram_normalized_total
#print axioms gram_normalized_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
