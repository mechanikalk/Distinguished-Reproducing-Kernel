import ThermalMassDivides
import ThermalBandJump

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

/-- The joint total lies below the unit, so it cannot itself
    count a finite set of states. -/
theorem thermal_mass_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (pf : ro_positive Q e o F) (pz : ro_positive Q e o Z)
    (sf : am_mul Q e o s F x) (xc : IntrinsicSum Q x c l)
    (dz : am_mul Q e o d Z i) (li : am_mul Q e o l i e) :
    ro_less Q e o Z e ∧ ¬ rc_count Q e o Z := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have er := roc_next w two
  have es := ro_trans w er (roc_next w three)
  have ec := thermal_positive_product_lt w (ro_unit w) (ro_unit w) er er am_one_left four
  have ed := thermal_positive_product_lt w (ro_unit w) (ro_unit w) es es am_one_left nine
  have el := ro_trans w ec ⟨x,ro_times w ps pf sf,an_swap w xc⟩
  have ie := thermal_contact_order w (ro_unit w) el am_one_left li
  have ze := (ro_dilate w (ro_times w ps ps nine) dz (am_one_right w (ad_axis w dz))).mpr
    (ro_trans w ie ed)
  exact ⟨ze,thermal_subunit_noncount w pz ze⟩

/-- Every positive continuation of a positive stage has a peak
    strictly above nine. Use the actual compact diagonal inside it. -/
theorem thermal_mass_later_peak (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' F' : X → Prop} (top : RadiusPeak Q e o E' x m)
    (later : RadiusPeak Q e o F' y n)
    (run : RetentionAfter Q e o K L E' j F') (nj : ¬ SameRow Q j o)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) : ro_less Q e o d n := by
  obtain ⟨v,t,h,b,_,_,_,em,hh,hb,vv,tn⟩ := thermal_next_inside w k' l' top later run nj
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  obtain ⟨u,cu,eu⟩ := thermal_count_before w cm pm
  have rh := thermal_le_add w (thermal_le_same w am_refl) ⟨u,roc_nonnegative w cu,eu⟩ two em
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ph := ro_rise w (ro_unit w).1 pm em
  obtain ⟨k,rh',_⟩ := am_total w (ad_axis w four) h
  have cb := thermal_le_trans w (thermal_le_scale w pr.1 rh four rh')
    (thermal_le_scale w ph.1 rh (aq_comm w rh' (ad_axis w hh)) hh)
  have rb := am_closed w hh (ad_axis w hh)
  have bv := (ro_dilate w (ro_times w ph ph hh) (am_one_right w rb)
    (aq_comm w hb rb)).mp ⟨m,pm,em⟩
  have sc := thermal_regroup w three two ((ri_double w two).mp four)
  have sv := ro_trans w (roc_next w sc) (thermal_le_lt w cb bv)
  have ps := ro_rise w pr.1 (ro_unit w) three
  exact thermal_strict_weak w (thermal_positive_product_lt w ps ps sv sv nine vv) tn

/-- A count radius larger than nine cannot divide nine. -/
theorem thermal_no_large_divisor (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (dm : ro_less Q e o d m)
    (divides : ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧ am_mul Q e o m v d) : False := by
  obtain ⟨v,cv,nv,mv⟩ := divides
  obtain ⟨i,ci,ei⟩ := thermal_count_before w cv ⟨roc_nonnegative w cv,nv⟩
  have md := thermal_le_scale w (roc_nonnegative w cm) ⟨i,roc_nonnegative w ci,ei⟩
    (am_one_right w (ad_axis w mv)) mv
  exact ro_strict w (thermal_strict_weak w dm md) am_refl

#print axioms thermal_mass_small
#print axioms thermal_mass_later_peak
#print axioms thermal_no_large_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
