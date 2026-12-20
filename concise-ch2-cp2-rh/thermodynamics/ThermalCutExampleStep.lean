import ThermalCutFactors
import ThermalDensityOrder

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

/-- A strict example on the far side of the cutoff. For counts
    (2,3) the repeated form diagonal H is the original kernel
    diagonal. The multipliers are H² and H, and v*H=1. -/
theorem thermal_cut_example_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L r s x y q R S V)
    (row : ShellRow Q e o K L y H t E C J) (ve : am_mul Q e o v E R) :
    ro_less Q e o e H ∧ am_mul Q e o v H e ∧ SameRow Q R C ∧ SameRow Q S H := by
  obtain ⟨h,_,d,_,_,H',_,E',C',_,p,_,v',first,last,px,_,_,hb,_,_,_,_,pa,ve',vc',_⟩ := step
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' first
  obtain ⟨_,HH,HC,_⟩ := thermal_coefficients w k' l' row
  have eq := hs_unique w last.1 row.1
  obtain ⟨_,EE,CC,_⟩ := thermal_density_same w k' l' last row eq
  have hd := rpow_succ (rpow_succ (rpow_one w (ad_axis w hh)) two hh) three hc
  have dh := am_trans (rpow_unique w hd hb) eq
  obtain ⟨_,g,pg,gd⟩ := (thermal_amplitude w k' first.2.2.1).2 p px
  have vg := rpow_unique w pa (rpow_succ (rpow_one w (ad_axis w pg)) two pg)
  have vh := am_move w gd (am_rev vg) dh am_refl
  have ph := compact_positive w row.1
  have pE := ro_times w ph (ro_times w ph ph HH) HC
  have vv := (am_cancel w pE.2
    (aq_comm w (am_move w ve' am_refl EE am_refl) (am_star_axis w (ro_self w pE.1)))
    (aq_comm w ve (am_star_axis w (ro_self w pE.1)))).mpr am_refl
  have vc := am_move w vc' am_refl CC am_refl
  exact ⟨ro_lt_rows w (thermal_above w k' nx first.2.2.1) am_refl dh,
    am_move w vh vv am_refl am_refl,am_rev (am_assoc w vh HC am_one_left
      (am_move w ve (am_rev vv) am_refl am_refl)),am_rev (am_assoc w vh HH am_one_left vc)⟩

#print axioms thermal_cut_example_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
