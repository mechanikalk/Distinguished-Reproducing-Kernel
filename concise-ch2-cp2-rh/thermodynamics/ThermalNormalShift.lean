import ThermalModeGeometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Changing the ratio from T to cT compares the two products
    of measured diagonals. The normalized shift is the complement
    d of c. Both coefficients come from the original radii. -/
theorem thermal_normal_shift (w : rw_marked Q e o f M D P)
    (ns : ¬ SameRow Q s o)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (ct : am_mul Q e o c T S) (cd : IntrinsicSum Q c d e) :
    ∃ F l m C u, am_mul Q e o F R N ∧
      (∀ h, am_mul Q e o h R N ↔ SameRow Q h F) ∧ ShiftFit Q e o d A G F ∧
      am_mul Q e o p y l ∧ am_mul Q e o q z m ∧
      IntrinsicSum Q l m C ∧ am_mul Q e o d C u ∧ IntrinsicSum Q B u A := by
  obtain ⟨ep,eq,pq,pg,prod,_,_,_,_,a,b,g,t,v,rt,ra,sb,at',xt,xa,bv,wv,wb⟩ :=
    thermal_geometry_read w first
  obtain ⟨ei,ej,ij,_,prod',_,_,pr,_,a',b',g',t',v',rs,ra',sb',at'',yt,_,bv',zv,_⟩ :=
    thermal_geometry_read w next
  obtain ⟨ca,cb⟩ := thermal_transport_quadrance w ns ct rt rs ra sb ra' sb'
  obtain ⟨h,f',l,I,dp,eh,_,fy,py,dl,ii⟩ :=
    thermal_transport_spread w cd ca at' at'' xt yt xa ep ei
  obtain ⟨k,g'',m,J,dq,ek,_,gz,qz,dm,jj⟩ :=
    thermal_transport_spread w cd cb bv bv' wv zv wb eq ej
  obtain ⟨F,fg,_⟩ := am_total w (ad_axis w fy) g''
  obtain ⟨C,lm⟩ := (an_group w).reversible.toProbeSum.total l m
  obtain ⟨u,dc,_⟩ := am_total w (ad_axis w dp) C
  have fr := aq_quad w fy gz fg prod' prod
  refine ⟨F,l,m,C,u,fr,?_,thermal_fit_product w pq pg dp eh dq ek fg,py,qz,lm,dc,
    raq_medial w ii jj ij (ag_distrib w lm dl dm dc) pq⟩
  intro h
  have rr := am_star_axis w (ro_self w pr.1)
  exact ⟨fun hr => (am_cancel w pr.2 (aq_comm w hr rr) (aq_comm w fr rr)).mpr am_refl,
    fun hf => am_move w fr (am_rev hf) am_refl am_refl⟩

/-- Evaluating at a full loss of the ratio recovers the product
    itself. This is the same polynomial as at all nonzero ratios. -/
theorem thermal_normal_endpoint (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N) :
    ShiftFit Q e o e A G N := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ns := (ro_rise w pr.1 (ro_unit w) three).2
  have zero : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨F,_,_,_,_,fe,_,⟨l,m,n,eg,al,em,en⟩,_⟩ := thermal_normal_shift w ns first
    (thermal_origin_pair w k' l' two three) am_zero_left zero
  have fn := am_congr w (am_one_right w (ad_axis w fe)) fe am_refl am_refl
  exact ⟨l,m,n,eg,al,em,(ag_rows w am_refl am_refl fn).mp en⟩

#print axioms thermal_normal_shift
#print axioms thermal_normal_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
