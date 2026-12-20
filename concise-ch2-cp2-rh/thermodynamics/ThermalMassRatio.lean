import ThermalMassAt
import ThermalRatioExchange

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

/-- The quotient of the two denominators also divides the two
    totals in reverse order. Its squared radius is strictly smaller
    than the increase of F since 3F+4 is greater than three. -/
theorem thermal_mass_ratio (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (pf : ro_positive Q e o F) (pu : ro_positive Q e o u)
    (fu : IntrinsicSum Q F u B)
    (sf : am_mul Q e o s F x) (xc : IntrinsicSum Q x c l)
    (dz : am_mul Q e o d Z i) (li : am_mul Q e o l i e)
    (sb : am_mul Q e o s B y) (yc : IntrinsicSum Q y c n)
    (dv : am_mul Q e o d V j) (nj : am_mul Q e o n j e) :
    ro_less Q e o V Z ∧
    ∃ t q h, am_mul Q e o l t n ∧ am_mul Q e o t V Z ∧ RadialCell Q e o t q h ∧
      ro_positive Q e o h ∧ ro_less Q e o h u := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pd := ro_times w ps ps nine
  have sc := thermal_regroup w three two ((ri_double w two).mp four)
  have sl := ro_trans w (show ro_less Q e o s c from ⟨e,ro_unit w,sc⟩)
    ⟨x,ro_times w ps pf sf,an_swap w xc⟩
  have pl := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sl)
  obtain ⟨b,su,_⟩ := am_total w (ad_axis w sf) u
  have xb := ag_distrib w fu sf su sb
  have lb := thermal_regroup w (an_swap w xc) xb (an_swap w yc)
  have ln : ro_less Q e o l n := ⟨b,ro_times w ps pu su,lb⟩
  have pn := ro_rise w pl.1 (ro_times w ps pu su) lb
  have vz := (ro_dilate w pd dv dz).mpr (thermal_contact_order w pl ln li nj)
  obtain ⟨t,form,lt⟩ := thermal_form_quotient w pl pn (.inr ln)
  obtain ⟨q,h,cell⟩ := thermal_cell_exists w form
  obtain ⟨pt,_,_,eh,_⟩ := thermal_cell_read w cell
  have rl := ad_axis w lt
  have rt := am_star_axis w (ro_self w pt.1)
  have et := (ro_dilate w pl (am_one_right w rl) lt).mpr ln
  have ph := (ro_pos_iff w).mpr ((thermal_translate w
    ((rc_add_zero w am_refl).mpr (am_refl (x := e))) eh).mpr et)
  obtain ⟨v,lh,_⟩ := am_total w rl h
  have lh' := am_move w lh am_refl am_refl ((an_group w).cancel
    (ag_distrib w eh (am_one_right w rl) lh lt) lb am_refl)
  obtain ⟨a,sh,_⟩ := am_total w (ad_axis w sf) h
  have rh := am_star_axis w (ro_self w ph.1)
  have hu := (ro_dilate w ps sh su).mpr
    ((ro_dilate w ph (aq_comm w sh rh) (aq_comm w lh' rh)).mp sl)
  obtain ⟨g,tj,_⟩ := am_total w rt j
  obtain ⟨z,lg,_⟩ := am_total w rl g
  have gi := (am_cancel w pl.2 lg li).mpr (am_rev (am_assoc w lt tj nj lg))
  have ti := am_move w tj am_refl am_refl gi
  obtain ⟨m,tv,_⟩ := am_total w rt V
  have dm := raq_cross w tv dv ti
  exact ⟨vz,t,q,h,lt,am_move w tv am_refl am_refl ((am_cancel w pd.2 dm dz).mpr am_refl),
    cell,ph,hu⟩

#print axioms thermal_mass_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
