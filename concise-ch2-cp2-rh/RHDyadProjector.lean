import RHCarrierTrace
import RHProjector
import RHGramRatios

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


theorem carrier_scale (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (U : X × X) :
    ∃ V, hs_smul Q e o a U V := by
  obtain ⟨x,ax,_⟩ := am_total w ra U.1
  obtain ⟨y,ay,_⟩ := am_total w ra U.2
  exact ⟨(x,y),ax,ay⟩

theorem carrier_factor (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bu : hs_smul Q e o b U V) (cu : hs_smul Q e o c U W) :
    hs_smul Q e o a V W := by
  obtain ⟨_,av,_⟩ := am_total w (ad_axis w ab) V.1
  obtain ⟨_,ax,_⟩ := am_total w (ad_axis w ab) V.2
  exact ⟨am_move w av am_refl am_refl (am_rev (am_assoc w ab bu.1 cu.1 av)),
    am_move w ax am_refl am_refl (am_rev (am_assoc w ab bu.2 cu.2 ax))⟩

theorem dyad_output (w : rw_marked Q e o f M D P)
    (dy : Dyad Q e o sign A C R) (r : R U V) : Aligned Q e V.1 := by
  obtain ⟨_,_,s⟩ := dy.2.2.2 _ _ r
  exact am_closed w s.1 dy.2.1

/-- The image vector in a rank-one description of P is Z/h(Z,Z).
    Testing that vector against any endpoint reads an outgoing ratio. -/
theorem projector_dyad (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) :
    ∃ C, Dyad Q e o sign Z C (Projector Q e o sign Z) ∧
      ∀ B t, hs_form Q e o sign C B t ↔ OutgoingRatio Q e o (hs_form Q e o sign) Z B t := by
  obtain ⟨r,rr,_,_,dr,rd,_⟩ := am_inverse w (hs_axis w zz) nd
  obtain ⟨C,rz⟩ := carrier_scale w rr Z
  have rz' := (hs_args w zz).1
  refine ⟨C,⟨rz',am_closed w rz.1 rz',fun _ => projector_total w zz nd,?_⟩,?_⟩
  · intro U V p
    have saved := p
    obtain ⟨_,a,_,_,_,az,_⟩ := saved
    obtain ⟨_,i,id',iz⟩ := (projector_at w zz az).mp p
    exact ⟨a,az,carrier_factor w (am_compose w id' dr (am_one_right w (ad_axis w id'))) rz iz⟩
  intro B t
  constructor
  · intro h
    obtain ⟨a,zb⟩ := hs_total w sign rz' (hs_args w h).2 Z.2 B.2
    obtain ⟨_,ra,_⟩ := am_total w rr a
    have rt := am_move w ra am_refl am_refl (hs_unique w (hs_first w zb rz.1 rz.2 ra) h)
    exact ⟨d,a,zz,zb,nd,am_compose w (aq_comm w rt (hs_axis w zb)) rd
      (am_one_right w (hs_axis w zb))⟩
  intro h
  have saved := h
  obtain ⟨_,_,_,zb,_⟩ := saved
  have td := ((gram_ratio_at w zz zb).mp h).2
  exact hs_first w zb rz.1 rz.2 (aq_comm w
    (am_compose w td dr (am_one_right w (ad_axis w td))) rr)

theorem projector_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) :
    CarrierTrace Q e o f (Projector Q e o sign Z) t ↔ t = e := by
  obtain ⟨C,dy,read⟩ := projector_dyad w zz nd
  refine ((dyad_trace w pin dy).trans ((read Z t).trans (gram_ratio_at w zz zz))).trans ?_
  constructor
  · rintro ⟨_,td⟩
    exact pin (rw_exact pin am_unit) ((am_cancel w nd (aq_comm w td (hs_axis w zz))
      (am_one_right w (hs_axis w zz))).mpr am_refl)
  intro eq
  subst t
  exact ⟨nd,am_one_left⟩

/-- Contracting the last projector multiplies by the outgoing
    normalized comparison, even when either factor is zero. -/
theorem projector_contract (w : rw_marked Q e o f M D P)
    (act : Projector Q e o sign B C U)
    (cb : hs_form Q e o sign C B x)
    (bc : OutgoingRatio Q e o (hs_form Q e o sign) B A y)
    (xy : am_mul Q e o x y t) : hs_form Q e o sign U A t := by
  obtain ⟨_,a,bb,ba,_,yd⟩ := bc
  obtain ⟨_,i,id',ib⟩ := (projector_at w bb cb).mp act
  exact hs_first w ba ib.1 ib.2 (by
    obtain ⟨_,ip,_⟩ := am_total w (ad_axis w id') a
    exact am_move w ip am_refl am_refl
      (am_rev (am_assoc w id' (aq_comm w yd (hs_axis w bb)) xy ip)))

#print axioms carrier_scale
#print axioms carrier_factor
#print axioms dyad_output
#print axioms projector_dyad
#print axioms projector_trace
#print axioms projector_contract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
