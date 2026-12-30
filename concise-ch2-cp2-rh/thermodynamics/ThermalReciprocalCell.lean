import ThermalPeakModes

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

/-- The count pair 2(1+m),1 is read on the inverse radius.
    Its first quadrance is exactly the spread of the outer mode. -/
theorem thermal_reciprocal_cell (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h a)
    (pm : ro_positive Q e o m) (mp : am_mul Q e o m p e)
    (ht : am_mul Q e o h t e) (as' : am_mul Q e o a S e)
    (ps : ro_positive Q e o S) (geo : ModeGeometry Q e o K L r s S x W i j A G N) :
    IntrinsicSum Q S S t ∧ SameRow Q i p ∧ PeakRatio Q e o K L r s p S := by
  obtain ⟨_,_,u,_,ss,_,_,_,cell⟩ := thermal_outer_mode w two three geo ps
  have ph := ro_rise w pm.1 (ro_unit w) mh
  have rh := am_star_axis w (ro_self w ph.1)
  have hr := aq_comm w (thermal_twice w two hh) rh
  obtain ⟨v,hu,_⟩ := am_total w rh u
  have he := am_move w hu am_refl am_refl
    (am_rev (am_assoc w hr (thermal_twice w two ss) as' hu))
  have ut := (am_cancel w ph.2 he ht).mpr am_refl
  obtain ⟨_,_,_,ei,xu,_⟩ := thermal_cell_read w cell
  have hi := raq_cross w xu he (am_one_right w (ad_axis w xu))
  obtain ⟨z,mi,_⟩ := am_total w (ad_axis w mp) i
  have ze := (an_group w).cancel (an_swap w (ad_right w (an_group w) mh mi am_one_left hi))
    (an_swap w ei) am_refl
  have ip := (am_cancel w pm.2 mi mp).mpr ze
  obtain ⟨fits,maximal,_⟩ := thermal_mode_maximum w two three geo ps ip
  exact ⟨(ag_rows w am_refl am_refl ut).mp ss,ip,fits,maximal⟩

#print axioms thermal_reciprocal_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
