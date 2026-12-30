import ThermalContactCell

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

/-- The equality case in the contact comparison. If z touches the
    positive scalar d and has the squared radius of the inverse u,
    the two points agree as rows. No preferred axis for z is assumed. -/
theorem thermal_contact_tie (w : rw_marked Q e o f M D P) (ee : Q e e)
    (pd : ro_positive Q e o d) (du : am_mul Q e o d u e)
    (uu : am_mul Q e o u u p) :
    Q d u ∧ ∀ z, Q d z → ap_value Q e o z z p → SameRow Q z u := by
  have pu := inverse_positive w pd du
  have ru := ad_axis w uu
  have ud := am_reverse w du
  have ed := ap_swap w (ap_scalar w (ad_axis w du)) (ro_self w pd.1)
  have hit := ap_linear w ed (am_one_right w ru) ud
  have ud' := (thermal_contact_one w ee).mpr hit
  refine ⟨w.1 _ _ ud',?_⟩
  intro z dz zz
  have pp := ro_times w pu pu uu
  have rp := am_closed w uu ru
  obtain ⟨y,py,_⟩ := am_total w rp d
  have mul := am_move w py am_refl am_refl
    (am_assoc w uu ud py (am_one_right w ru))
  have uz := ap_linear w ((thermal_contact_one w ee).mp dz) mul (am_one_right w rp)
  have zu := ap_swap w uz (ro_self w pp.1)
  have diag := norm_pair_axis w (p:=u) ⟨u,ro_self w pu.1,uu⟩
  obtain ⟨g,gg,_⟩ := am_total w rp p
  have along := (rm_cauchy w zz diag zu uz gg gg).2.1.mp am_refl
  exact ge_touch along (w.1 _ _ dz) ud'

/-- Compare the contact radius with the inverse of an upper radius.
    Equality forces the touching input itself to attain that upper radius. -/
theorem thermal_contact_floor (w : rw_marked Q e o f M D P) (ee : Q e e)
    (yy : ap_value Q e o y y i) (zz : ap_value Q e o z z t)
    (yz : Q y z) (im : RadialLe Q e o i m)
    (pm : ro_positive Q e o m) (mp : am_mul Q e o m p e) :
    RadialLe Q e o p t ∧ (SameRow Q t p → SameRow Q i m) := by
  have one := (thermal_contact_one w ee).mp yz
  have back := ap_swap w one (ro_self w (ro_unit w).1)
  have nt := ro_diag w zz
  have rt := am_star_axis w (ro_self w nt)
  obtain ⟨v,ti,_⟩ := am_total w rt i
  obtain ⟨h,tm,_⟩ := am_total w rt m
  obtain ⟨⟨j,nj,ej⟩,_⟩ := rm_cauchy w zz yy back one ti (am_one_left (x:=e))
  have ev : RadialLe Q e o e v := ⟨j,nj,ej⟩
  have vh := thermal_le_scale w nt im ti tm
  have eh := thermal_le_trans w ev vh
  have mt := aq_comm w tm (ad_axis w mp)
  have pp := inverse_positive w pm mp
  constructor
  · rcases ro_total w (ro_self w pp.1) (ro_self w nt) with eq|lt|gt
    · exact thermal_le_same w eq
    · exact thermal_weak lt
    exact False.elim (ro_strict w (thermal_le_lt w eh ((ro_dilate w pm mt mp).mp gt)) am_refl)
  intro tp
  have he := am_congr w mt mp am_refl tp
  have ve := (rc_add_zero w (thermal_gap_vanishes w ej nj vh (am_rev he))).mp ej
  exact (am_cancel w (ro_pos_transfer w pp (am_rev tp)).2 ti tm).mpr
    (am_trans (am_rev ve) (am_rev he))

#print axioms thermal_contact_tie
#print axioms thermal_contact_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
