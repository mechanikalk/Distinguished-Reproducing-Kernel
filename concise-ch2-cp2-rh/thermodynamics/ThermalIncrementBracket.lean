import ThermalIncrementCell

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

/-- The transported increment g = dA+jF is strictly between
    j times the quotient quadrance and J times the quotient
    squared radius. This includes the initial shell j=0. -/
theorem thermal_increment_bracket (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (nj : ro_real_square Q e o j)
    (pA : ro_positive Q e o A) (qF : ro_less Q e o q F)
    (Fi : ro_less Q e o F i) (Ab : ro_less Q e o A b)
    (ai : am_mul Q e o a i b) (ca : am_mul Q e o c a i)
    (di : am_mul Q e o d i U) (cj : am_mul Q e o c j V)
    (uv : IntrinsicSum Q U V J)
    (da : am_mul Q e o d A m) (jf : am_mul Q e o j F n)
    (mn : IntrinsicSum Q m n g)
    (jq : am_mul Q e o j q l) (aJ : am_mul Q e o a J u) :
    ro_less Q e o l g ∧ ro_less Q e o g u := by
  have lg := thermal_le_lt w (thermal_le_scale w nj (thermal_weak qF) jq jf)
    ⟨m,ro_times w pd pA da,an_swap w mn⟩
  have ra := ad_axis w ai
  have rj := ad_axis w jf
  have ri := am_closed w ca ra
  obtain ⟨x,db,_⟩ := am_total w (ad_axis w di) b
  obtain ⟨y,ji,_⟩ := am_total w rj i
  have ux := am_compose w di (aq_comm w ai ri) db
  have vy := am_compose w (aq_comm w cj rj) ca ji
  have xy := ag_distrib w uv (aq_comm w ux ra) (aq_comm w vy ra) aJ
  obtain ⟨t,xn⟩ := (an_group w).reversible.toProbeSum.total x n
  have gt := (thermal_translate w (an_swap w mn) (an_swap w xn)).mp ((ro_dilate w pd da db).mp Ab)
  exact ⟨lg,thermal_strict_weak w gt (thermal_le_add w (thermal_le_same w am_refl)
    (thermal_le_scale w nj (thermal_weak Fi) jf ji) xn xy)⟩

#print axioms thermal_increment_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
