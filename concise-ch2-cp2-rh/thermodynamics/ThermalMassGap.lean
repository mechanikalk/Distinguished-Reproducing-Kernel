import ThermalMassThreshold
import ThermalRawFour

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

/-- From A+u=U and B+v=V, the product gap is Av+uV.
    When both individual gaps are below h, it is below (U+V)h. -/
theorem thermal_mass_gap (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o A) (pV : ro_positive Q e o V)
    (au : IntrinsicSum Q A u U) (bv : IntrinsicSum Q B v V)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v)
    (uh : ro_less Q e o u h) (vh : ro_less Q e o v h)
    (ab : am_mul Q e o A B g) (uv : am_mul Q e o U V Z)
    (sum : IntrinsicSum Q U V i) (ih : am_mul Q e o i h j) :
    ∃ k, IntrinsicSum Q g k Z ∧ ro_positive Q e o k ∧ ro_less Q e o k j := by
  have ra := ad_axis w ab
  have ru := am_star_axis w (ro_self w pu.1)
  have rv := am_star_axis w (ro_self w pV.1)
  have ph := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pu) uh)
  have rh := am_star_axis w (ro_self w ph.1)
  obtain ⟨a,av,_⟩ := am_total w ra v
  obtain ⟨b,uV,_⟩ := am_total w ru V
  obtain ⟨c,aV,_⟩ := am_total w ra V
  obtain ⟨k,add⟩ := (an_group w).reversible.toProbeSum.total a b
  have gap := az_rotate w (ag_distrib w bv ab av aV) add (ad_right w (an_group w) au aV uV uv)
  obtain ⟨x,ah,_⟩ := am_total w ra h
  obtain ⟨y,UH,_⟩ := am_total w (ad_axis w uv) h
  obtain ⟨z,VH,_⟩ := am_total w rv h
  have xy := (ro_dilate w ph (aq_comm w ah rh) (aq_comm w UH rh)).mp ⟨u,pu,au⟩
  have ay := ro_trans w ((ro_dilate w pa av ah).mp vh) xy
  have bz := (ro_dilate w pV (aq_comm w uV rv) VH).mp uh
  exact ⟨k,gap,ro_rise w (ro_times w pa pv av).1 (ro_times w pu pV uV) add,
    thermal_add_lt w ay bz add (ad_right w (an_group w) sum UH VH ih)⟩

#print axioms thermal_mass_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
