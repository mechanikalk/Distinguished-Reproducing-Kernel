import ThermalCalibration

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

/-- Two measurements of one mode. Their common normalization
    gives u(αB) = v(αY) even when their counts are unrelated. -/
theorem thermal_mixed_calibration (w : rw_marked Q e o f M D P)
    (nr : ¬ SameRow Q r o) (ry : Aligned Q e Y) (rb : Aligned Q e B)
    (ur : Aligned Q e u) (vr : Aligned Q e v)
    (ru : am_mul Q e o r u A) (sy : am_mul Q e o s Y A)
    (rv : am_mul Q e o r v C) (sb : am_mul Q e o s B C)
    (ay : am_mul Q e o a Y p) (ab : am_mul Q e o a B q) :
    ∃ z, am_mul Q e o u q z ∧ am_mul Q e o v p z := by
  obtain ⟨b,yb,_⟩ := am_total w ry B
  obtain ⟨d,sd,_⟩ := am_total w (ad_axis w sy) b
  obtain ⟨g,ub,_⟩ := am_total w ur B
  obtain ⟨h,vy,_⟩ := am_total w vr Y
  have left := thermal_reassociate w ru ub (am_compose w sy yb sd)
  have right := thermal_reassociate w rv vy (am_compose w sb (aq_comm w yb rb) sd)
  have gh := (am_cancel w nr left right).mpr am_refl
  obtain ⟨z,ag,_⟩ := am_total w (ad_axis w ay) g
  exact ⟨z,raq_cross w ab ub ag,raq_cross w ay vy (am_move w ag am_refl gh am_refl)⟩

/-- The same cross term cancels between the two temperatures.
    The signed increment in a mode is exactly the temperature
    increment times the product of the two multipliers. -/
theorem thermal_channel_secant (w : rw_marked Q e o f M D P)
    (nr : ¬ SameRow Q r o) (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (px : ro_positive Q e o x)
    (pw : ro_positive Q e o W) (tx : am_mul Q e o T x u) (sw : am_mul Q e o S W v)
    (ru : am_mul Q e o r u A) (sy : am_mul Q e o s Y A)
    (rv : am_mul Q e o r v C) (sb : am_mul Q e o s B C)
    (ay : am_mul Q e o a Y p) (ab : am_mul Q e o a B q)
    (ex : IntrinsicSum Q e p x) (ew : IntrinsicSum Q e q W)
    (ts : IntrinsicSum Q T d S) :
    ∃ h g, am_mul Q e o x W h ∧ am_mul Q e o h d g ∧ IntrinsicSum Q u g v := by
  have rx := am_star_axis w (ro_self w px.1)
  have rw := am_star_axis w (ro_self w pw.1)
  have ur := am_closed w tx rx
  have vr := am_closed w sw rw
  obtain ⟨z,uq,vp⟩ := thermal_mixed_calibration w nr (am_star_axis w (ro_self w py.1))
    (am_star_axis w (ro_self w pb.1)) ur vr ru sy rv sb ay ab
  obtain ⟨h,xw,_⟩ := am_total w rx W
  obtain ⟨i,uw,_⟩ := am_total w ur W
  obtain ⟨j,vx,_⟩ := am_total w vr x
  have th := thermal_reassociate w tx xw uw
  have sh := thermal_reassociate w sw (aq_comm w xw rw) vx
  have rh := am_closed w xw rw
  obtain ⟨g,hd,_⟩ := am_total w rh d
  have ig := ag_distrib w ts (aq_comm w th rh) hd (aq_comm w sh rh)
  have ui := ag_distrib w ew (am_one_right w ur) uq uw
  have vj := ag_distrib w ex (am_one_right w vr) vp vx
  exact ⟨h,g,xw,hd,an_swap w (az_difference w ig (an_swap w vj) (an_swap w ui))⟩

#print axioms thermal_mixed_calibration
#print axioms thermal_channel_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
