import ThermalModeRecord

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

/-- The fit and the radial increment give strict order on
    both components. Nothing evolves in this comparison. -/
theorem thermal_normal_order (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o T) (pr : ro_positive Q e o R)
    (pa : ro_positive Q e o A) (pg : ro_positive Q e o G)
    (pc : ro_positive Q e o C)
    (ct : am_mul Q e o c T S) (cd : IntrinsicSum Q c d e)
    (fr : am_mul Q e o F R N) (fit : ShiftFit Q e o d A G F)
    (dc : am_mul Q e o d C u) (bu : IntrinsicSum Q B u A)
    (lt : ro_less Q e o S T) :
    ro_positive Q e o d ∧ ro_less Q e o B A ∧ ro_less Q e o R N := by
  have rt := am_star_axis w (ro_self w pt.1)
  have ce := (ro_dilate w pt (aq_comm w ct rt) (am_one_right w rt)).mpr lt
  have co : IntrinsicSum Q c o c := (rc_add_zero w am_refl).mpr am_refl
  have pd := (ro_pos_iff w).mpr ((thermal_translate w co cd).mpr ce)
  obtain ⟨l,m,k,dg,al,dm,ek⟩ := fit
  have pk := ro_times w pd (ro_rise w pa.1 (ro_times w pd pg dg) al) dm
  have rr := am_star_axis w (ro_self w pr.1)
  exact ⟨pd,⟨u,ro_times w pd pc dc,bu⟩,
    (ro_dilate w pr (am_one_right w rr) (aq_comm w fr rr)).mp ⟨k,pk,ek⟩⟩

/-- The coefficient from the change in the sum of radii and
    the second sum add to the excess of the energy secant over two. -/
theorem thermal_capacity_link (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (rw : Aligned Q e W)
    (two : IntrinsicSum Q e e r) (ep : IntrinsicSum Q e p x) (eq : IntrinsicSum Q e q W)
    (ei : IntrinsicSum Q e i y) (ej : IntrinsicSum Q e j z) (ij : IntrinsicSum Q i j B)
    (py : am_mul Q e o p y l) (qz : am_mul Q e o q z m)
    (lm : IntrinsicSum Q l m C) (cb : IntrinsicSum Q C B J) :
    ∃ h k t, am_mul Q e o x y h ∧ am_mul Q e o W z k ∧
      IntrinsicSum Q h k t ∧ IntrinsicSum Q r J t := by
  obtain ⟨h,xy,_⟩ := am_total w rx y
  obtain ⟨k,wz,_⟩ := am_total w rw z
  obtain ⟨t,hk⟩ := (an_group w).reversible.toProbeSum.total h k
  obtain ⟨a,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  have yl := ad_right w (an_group w) ep am_one_left py xy
  have zm := ad_right w (an_group w) eq am_one_left qz wz
  have ac := raq_medial w yl zm yz lm hk
  exact ⟨h,k,t,xy,wz,hk,az_rotate w (raq_medial w ei ej two ij yz) (an_swap w cb) ac⟩

#print axioms thermal_normal_order
#print axioms thermal_capacity_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
