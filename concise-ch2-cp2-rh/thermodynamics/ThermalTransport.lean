import ThermalGainCut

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

/-- Transport a ratio of temperatures through each measured
    quadrance. The common scale c can have either order relative
    to the unit. -/
theorem thermal_transport_quadrance (w : rw_marked Q e o f M D P)
    (ns : ¬ SameRow Q s o) (ct : am_mul Q e o c T S)
    (rt : am_mul Q e o r T a) (rs : am_mul Q e o r S b)
    (ra : am_mul Q e o r a g) (sy : am_mul Q e o s y g)
    (rb : am_mul Q e o r b h) (sz : am_mul Q e o s z h) :
    am_mul Q e o c a b ∧ am_mul Q e o c y z := by
  have ca := raq_cross w rt ct rs
  have cg := raq_cross w ra ca rb
  obtain ⟨i,cy,_⟩ := am_total w (ad_axis w ct) y
  have si := raq_cross w cy sy cg
  exact ⟨ca,am_move w cy am_refl am_refl ((am_cancel w ns si sz).mpr am_refl)⟩

/-- Let q' = c q and c+d = 1. Read the new spread t' on
    the initial diagonal x. This gives the linear factor
    x t' = 1+d p and hence x=(1+d p)x'. -/
theorem thermal_transport_spread (w : rw_marked Q e o f M D P)
    (cd : IntrinsicSum Q c d e) (cq : am_mul Q e o c q b)
    (qt : IntrinsicSum Q q t e) (bu : IntrinsicSum Q b u e)
    (xt : am_mul Q e o x t e) (xu : am_mul Q e o y u e)
    (xq : am_mul Q e o x q p) (ep : IntrinsicSum Q e p x)
    (ej : IntrinsicSum Q e j y) :
    ∃ h F l i, am_mul Q e o d p h ∧ IntrinsicSum Q e h F ∧
      am_mul Q e o x u F ∧ am_mul Q e o F y x ∧
      am_mul Q e o p y l ∧ am_mul Q e o d l i ∧ IntrinsicSum Q j i p := by
  have rd := az_diff_axis w (ad_axis w cq) am_unit cd
  obtain ⟨v,dq,_⟩ := am_total w rd q
  have bv := ad_right w (an_group w) cd cq dq am_one_left
  have tu := az_difference w qt bu bv
  obtain ⟨h,dp,_⟩ := am_total w rd p
  obtain ⟨F,xf,_⟩ := am_total w (ad_axis w xt) u
  have eh := ag_distrib w tu xt (raq_cross w dq xq dp) xf
  have fy := am_compose w xf (am_reverse w xu) (am_one_right w (ad_axis w xt))
  obtain ⟨i,hy,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w fy) eh) y
  obtain ⟨l,py,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w xt) ep) y
  have yi := ad_right w (an_group w) eh am_one_left hy fy
  exact ⟨h,F,l,i,dp,eh,xf,fy,py,thermal_reassociate w dp py hy,
    an_swap w (az_difference w yi ep ej)⟩

#print axioms thermal_transport_quadrance
#print axioms thermal_transport_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
