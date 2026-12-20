import ThermalEntropyTangent
import ThermalChordRead
import ThermalModeMaximum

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

/-- Compatibility with every subdivision follows by overlap with
    the report on the two restored shells. -/
theorem thermal_tangent_support (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (pt : ro_positive Q e o T)
    (vt : SameRow Q v T) : EntropyTangent Q e o K L r s c p q A G v := by
  constructor
  · intro S y z i j B H R I a b other ps ip report
    have st := (thermal_mode_radius_order w two other geo).1.mp ip
    obtain ⟨_,_,_,_,_,_,J,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tl,_,all⟩ :=
      thermal_chord_read w kc lp two three four geo other pt ps st
    obtain ⟨ji,lb,_⟩ := all I a b report
    obtain ⟨k,tb,_⟩ := am_total w (ad_axis w tl) b
    exact ⟨k,am_move w tb (am_rev vt) am_refl am_refl,
      thermal_le_scale w pt.1 lb (am_move w tl am_refl am_refl ji) tb⟩
  intro S y z i j B H R I a b other ps pi report
  have ts := (thermal_mode_radius_order w two geo other).1.mp pi
  obtain ⟨_,_,_,_,_,_,J,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tu,all⟩ :=
    thermal_chord_read w kc lp two three four other geo ps pt ts
  obtain ⟨ji,_,au⟩ := all I a b report
  obtain ⟨k,ta,_⟩ := am_total w (ad_axis w tu) a
  exact ⟨k,am_move w ta (am_rev vt) am_refl am_refl,
    thermal_le_scale w pt.1 au ta (am_move w tu am_refl am_refl ji)⟩

/-- Any successful trial is positive. An actual comparison below
    the anchor rules out a vacuous or unaligned trial. -/
theorem thermal_tangent_live (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (pt : ro_positive Q e o T)
    (other : ModeGeometry Q e o K L r s S y z i j B H R)
    (ps : ro_positive Q e o S) (st : ro_less Q e o S T)
    (trial : EntropyTangent Q e o K L r s c p q A G v) : ro_positive Q e o v := by
  obtain ⟨_,_,_,_,_,_,J,l,u,_,_,_,_,_,_,_,pj,_,chord,_,pu,_,_,_⟩ :=
    thermal_chord_read w kc lp two three four geo other pt ps st
  obtain ⟨b,vu,jb⟩ := trial.1 S y z i j B H R J l u other ps
    ((thermal_mode_radius_order w two other geo).1.mpr st) chord
  have ru := am_star_axis w (ro_self w pu.1)
  exact (ro_pos_iff w).mpr ((ro_dilate w pu (am_zero_right w ru) (aq_comm w vu ru)).mpr
    (thermal_strict_weak w ((ro_pos_iff w).mp pj) jb))

#print axioms thermal_tangent_support
#print axioms thermal_tangent_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
