import ThermalRatioGap
import ThermalMeanOrderPair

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

/-- Across any two positive factorizations of one reading, increasing
    the first factor means decreasing the second. -/
theorem thermal_chord_reverse (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a)
    (pd : ro_positive Q e o d) (ph : ro_positive Q e o h)
    (ab : am_mul Q e o a b J) (dh : am_mul Q e o d h J) :
    RadialLe Q e o a d ↔ RadialLe Q e o h b := by
  have rh := am_star_axis w (ro_self w ph.1)
  obtain ⟨k,ah,_⟩ := am_total w (ad_axis w ab) h
  have ha := aq_comm w ah rh
  have hd := aq_comm w dh rh
  have reverse := (ro_dilate w ph ha hd).trans (ro_dilate w pa ah ab).symm
  rcases ro_total w (ro_self w pa.1) (ro_self w pd.1) with eq|lt|gt
  · have hb := (am_cancel w pa.2 (am_move w dh (am_rev eq) am_refl am_refl) ab).mpr am_refl
    exact ⟨fun _ => thermal_le_same w hb,fun _ => thermal_le_same w eq⟩
  · exact ⟨fun _ => thermal_weak (reverse.mp lt),fun _ => thermal_weak lt⟩
  have bh := (ro_dilate w pa ab ah).mpr ((ro_dilate w ph hd ha).mp gt)
  exact ⟨fun le => False.elim (ro_strict w (thermal_le_lt w le gt) am_refl),
    fun le => False.elim (ro_strict w (thermal_le_lt w le bh) am_refl)⟩

/-- The full set of quotients of J by values in the measured
    interval is exactly the closed interval from S to T. -/
theorem thermal_chord_secant (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pl : ro_positive Q e o l)
    (tl : am_mul Q e o T l J) (su : am_mul Q e o S u J) :
    (∀ z, RadialLe Q e o l z → RadialLe Q e o z u →
      ∃ v, am_mul Q e o v z J ∧ RadialLe Q e o S v ∧ RadialLe Q e o v T) ∧
    ∀ v, (∃ z, RadialLe Q e o l z ∧ RadialLe Q e o z u ∧ am_mul Q e o v z J) ↔
      RadialLe Q e o S v ∧ RadialLe Q e o v T := by
  have pj := ro_times w pt pl tl
  have live : ∀ z, RadialLe Q e o l z → ro_positive Q e o z :=
    fun _ lz => (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pl) lz)
  have all : ∀ v z, RadialLe Q e o l z → RadialLe Q e o z u → am_mul Q e o v z J →
      RadialLe Q e o S v ∧ RadialLe Q e o v T := by
    intro v z lz zu vz
    have pz := live _ lz
    have rz := am_star_axis w (ro_self w pz.1)
    have pv := (ro_pos_iff w).mpr ((ro_dilate w pz (am_zero_right w rz)
      (aq_comm w vz rz)).mpr ((ro_pos_iff w).mp pj))
    exact ⟨(thermal_chord_reverse w ps pv pz su vz).mpr zu,
      (thermal_chord_reverse w pv pt pl vz tl).mpr lz⟩
  constructor
  · intro z lz zu
    obtain ⟨v,pv,zv,_⟩ := thermal_divide w (live _ lz) pj
    have vz := aq_comm w zv (am_star_axis w (ro_self w pv.1))
    exact ⟨v,vz,all _ _ lz zu vz⟩
  intro v
  constructor
  · rintro ⟨z,lz,zu,vz⟩
    exact all v z lz zu vz
  rintro ⟨sv,vt⟩
  have pv := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp ps) sv)
  obtain ⟨z,pz,vz,_⟩ := thermal_divide w pv pj
  exact ⟨z,(thermal_chord_reverse w pv pt pl vz tl).mp vt,
    (thermal_chord_reverse w ps pv pz su vz).mp sv,vz⟩

#print axioms thermal_chord_reverse
#print axioms thermal_chord_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
