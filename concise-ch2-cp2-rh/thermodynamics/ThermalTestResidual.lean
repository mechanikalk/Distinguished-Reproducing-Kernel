import ThermalResidualOrder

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

/-- Each isolated residual is a multiple of one trial total.
    Test any scale r below the unit without ordering the totals. -/
theorem thermal_test_residual (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o r) (pd : ro_positive Q e o d)
    (rd : IntrinsicSum Q r d p) (rp : am_mul Q e o r p i)
    (dd : IntrinsicSum Q d d g) (ig : IntrinsicSum Q i g e)
    (pu : ro_positive Q e o U) (uu : IntrinsicSum Q U U u)
    (u' : IntrinsicSum Q u u t) (tt : ro_less Q e o t T)
    (pm : am_mul Q e o p U m) (pt : am_mul Q e o p T n)
    (ma : ro_less Q e o m A) (bu : RadialLe Q e o B U)
    (ct : RadialLe Q e o C T) (ny : ro_less Q e o n Y)
    (pc : ro_positive Q e o c) (ce : ro_less Q e o c e)
    (px : ro_positive Q e o x) (xa : am_mul Q e o x a j) (xb : am_mul Q e o x b k)
    (cj : am_mul Q e o c A h) (ck : am_mul Q e o c B l)
    (hj : IntrinsicSum Q h j z) (lk : IntrinsicSum Q l k y)
    (az : IntrinsicSum Q A z C) (by' : IntrinsicSum Q B y Y)
    (ra : am_mul Q e o r a F) : ro_less Q e o F b := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ec⟩ := add e c
  have ps := ro_rise w (ro_unit w).1 pc ec
  have rs := am_star_axis w (ro_self w ps.1)
  obtain ⟨W,sw,_⟩ := am_total w rs U
  obtain ⟨H,ww⟩ := add W W
  obtain ⟨J,sj,_⟩ := am_total w rs A
  obtain ⟨N,sn,_⟩ := am_total w rs B
  obtain ⟨M',sm,_⟩ := am_total w rs m
  obtain ⟨v,cv,_⟩ := am_total w (ad_axis w cj) U
  obtain ⟨q,rv,_⟩ := am_total w (ad_axis w rp) j
  have ru := am_star_axis w (ro_self w pu.1)
  have vu := (ro_dilate w pu (aq_comm w cv ru) (am_one_right w ru)).mp ce
  have wu := (thermal_translate w (ad_right w (an_group w) ec am_one_left cv sw) uu).mp vu
  have jj := thermal_regroup w (ad_right w (an_group w) ec am_one_left cj sj) hj az
  have kk := thermal_regroup w (ad_right w (an_group w) ec am_one_left ck sn) lk by'
  have qb := thermal_residual_order w pr pd rd rp dd ig ww
    (ro_trans w (thermal_add_lt w wu wu ww u') tt) (raq_cross w sw pm sm) pt
    ((ro_dilate w ps sm sj).mp ma) (thermal_le_scale w ps.1 bu sn sw) ct ny jj kk rv
  exact (ro_dilate w px (raq_cross w ra xa rv) xb).mpr qb

#print axioms thermal_test_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
