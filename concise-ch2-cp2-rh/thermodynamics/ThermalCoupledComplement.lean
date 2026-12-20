import ThermalCoupledModes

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

/-- No equality of ratios or constraint on their sum is needed.
    Reciprocal first radii alone force the two first quadrances to
    add to the unit. Both ratios are fixed by their first radii. -/
theorem thermal_coupled_complement (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (mp : am_mul Q e o m p e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    (∃ t u, IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e) ∧
    ∀ T' S' F' G' a' b' A' N' U' V', CoupledModes Q e o K L r s m p T' S' F' G' a' b' A' N' U' V' →
      SameRow Q T T' ∧ SameRow Q S S' := by
  obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,_,_,_,_,_,_,outer,im,inner,kp,_⟩ := pair
  obtain ⟨ei,_,_,_,xy,px,_,_,_,t,_,_,_,_,rt,_,_,_,_,xt,_⟩ := thermal_geometry_read w outer
  obtain ⟨ek,_,_,_,yz,py,_,_,_,u,_,_,v,_,su,_,_,uv,yv,_⟩ := thermal_geometry_read w inner
  have ik := am_move w mp (am_rev im) (am_rev kp) am_refl
  obtain ⟨h,ih,_⟩ := am_total w (ad_axis w ik) y
  have eh := ag_distrib w ek (am_one_right w (ad_axis w ik)) ik ih
  have iy := am_move w ih am_refl am_refl ((an_group w).single eh (an_swap w ei))
  obtain ⟨g,yg,_⟩ := am_total w (ad_axis w yz) t
  have xg := raq_cross w yg xt (aq_comm w iy (ad_axis w yz))
  have ge := (am_cancel w px.2 xg (am_one_right w (ad_axis w xy))).mpr am_refl
  have tv := (am_cancel w py.2 yg yv).mpr ge
  refine ⟨⟨t,u,(ri_double w two).mp rt,(ri_double w two).mp su,
    (ag_rows w tv am_refl am_refl).mpr (an_swap w uv)⟩,?_⟩
  rintro _ _ _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out',jm,in',lp,_⟩
  exact ⟨(thermal_mode_radius_order w two outer out').2.1.mp (am_trans im (am_rev jm)),
    (thermal_mode_radius_order w two inner in').2.1.mp (am_trans kp (am_rev lp))⟩

#print axioms thermal_coupled_complement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
