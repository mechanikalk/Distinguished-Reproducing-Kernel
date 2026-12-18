import RHPlaneTrace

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


/-- The three diagonal entries are measured on the actual homogeneous
    basis. This definition is independent of the signed form and of any
    decomposition of the operator. -/
def CarrierTrace (Q : X → X → Prop) (e o f : X) (R : (X × X) → (X × X) → Prop) (t : X) :=
  ∃ U V W b c l, R (e,o) U ∧ R (o,e) V ∧ R (o,f) W ∧
    Aligned Q e U.1 ∧ ap_value Q e o V.2 e b ∧ ap_value Q e o W.2 f c ∧
    IntrinsicSum Q b c l ∧ IntrinsicSum Q U.1 l t

/-- R has the form x ↦ h(x,A) C. The image may be zero. -/
def Dyad (Q : X → X → Prop) (e o : X) (sign : Bool) (A C : X × X)
    (R : (X × X) → (X × X) → Prop) :=
  Aligned Q e A.1 ∧ Aligned Q e C.1 ∧ hs_defined Q e R ∧
    ∀ U V, R U V → ∃ a, hs_form Q e o sign U A a ∧ hs_smul Q e o a C V

theorem carrier_trace_axis (w : rw_marked Q e o f M D P) (h : CarrierTrace Q e o f R t) :
    Aligned Q e t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ra,rb,rc,bc,at'⟩ := h
  exact an_sum_axis w ra (an_sum_axis w rb.1 rc.1 bc) at'

theorem carrier_trace_total (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e R) (axis : ∀ U V, R U V → Aligned Q e V.1) :
    ∃ t, CarrierTrace Q e o f R t := by
  obtain ⟨U,hu⟩ := all (e,o) am_unit
  obtain ⟨V,hv⟩ := all (o,e) (am_null w)
  obtain ⟨W,hw⟩ := all (o,f) (am_null w)
  obtain ⟨b,rb,_⟩ := ap_total w V.2 e
  obtain ⟨c,rc,_⟩ := ap_total w W.2 f
  obtain ⟨l,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨t,ut⟩ := (an_group w).reversible.toProbeSum.total U.1 l
  exact ⟨t,U,V,W,b,c,l,hu,hv,hw,axis _ _ hu,rb,rc,bc,ut⟩

/-- Evaluate h(C,A) by expanding C along the three coordinate vectors.
    The two plane contributions are taken from the second and third
    columns of the operator. -/
theorem dyad_diagonal (w : rw_marked Q e o f M D P)
    (dy : Dyad Q e o sign A C R) (tr : CarrierTrace Q e o f R t) :
    hs_form Q e o sign C A t := by
  obtain ⟨_,rc,_,act⟩ := dy
  obtain ⟨U,V,W,b,c,l,hu,hv,hw,_,rb,rf,bc,ut⟩ := tr
  obtain ⟨_,a0,u0⟩ := act _ _ hu
  obtain ⟨_,a1,u1⟩ := act _ _ hv
  obtain ⟨_,a2,u2⟩ := act _ _ hw
  obtain ⟨p,q,k,rp,rq,qf,pk⟩ := av_coordinates w C.2
  obtain ⟨ce,cf⟩ := ap_coordinates w pk qf rp
  obtain ⟨_,bp,_⟩ := am_total w (ad_axis w u1.2) p
  obtain ⟨_,cq,_⟩ := am_total w (ad_axis w u2.2) q
  have sum := (ag_rows w (ap_unique w rb (ap_linear w ce u1.2 bp))
    (ap_unique w rf (ap_linear w cf u2.2 cq)) am_refl).mp bc
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have first := hs_first w a0 (am_one_right w rc) (am_zero_right w rc) (aq_comm w u0.1 rc)
  have second := hs_first w a1 (am_zero_right w rp) (am_one_right w rp) (aq_comm w bp rp)
  have third := hs_first w a2 (am_zero_right w rq) qf (aq_comm w cq rq)
  exact hs_add w first (hs_add w second third (zero o).1 pk sum)
    (zero C.1).2 (zero C.2).1 ut

theorem dyad_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (dy : Dyad Q e o sign A C R) :
    CarrierTrace Q e o f R t ↔ hs_form Q e o sign C A t := by
  refine ⟨dyad_diagonal w dy,?_⟩
  intro h
  obtain ⟨_,tr⟩ := carrier_trace_total w dy.2.2.1 (by
    intro U V act
    obtain ⟨_,_,s⟩ := dy.2.2.2 _ _ act
    exact am_closed w s.1 dy.2.1)
  have eq := pin (rw_exact pin (hs_axis w h)) (hs_unique w (dyad_diagonal w dy tr) h)
  exact eq ▸ tr

#print axioms CarrierTrace
#print axioms Dyad
#print axioms carrier_trace_axis
#print axioms carrier_trace_total
#print axioms dyad_diagonal
#print axioms dyad_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
