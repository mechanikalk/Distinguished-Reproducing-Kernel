import ThermalSinglePeak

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

/-- Conversely, a uniquely attained positive radius gives a unique
    blank on the shell at the reciprocal squared radius. -/
theorem thermal_peak_single (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {E' : X → Prop} (shell : RadialCell Q e o h q t)
    (top : RadiusPeak Q e o E' x m) (pm : ro_positive Q e o m) (mt : am_mul Q e o m t e)
    (only : ∀ y, E' y → ap_value Q e o y y m → SameRow Q y x) :
    SingleBlank Q e o L E' q := by
  have test := (thermal_contact_cell w ee kc lp).2
  obtain ⟨z,_,xz,zz,tie⟩ := thermal_inverse_contact w ee top.2.1 pm mt
  refine ⟨z,⟨thermal_blank_read w shell zz,x,top.1,(test x z).1.mpr xz⟩,?_⟩
  rintro v ⟨read,y,ey,lv⟩
  have vv := thermal_blank_point w shell read
  have yv := (test y v).1.mp lv
  obtain ⟨n,yy,_⟩ := ap_total w y y
  have nm := (thermal_contact_floor w ee yy vv yv (top.2.2 y n ey yy) pm mt).2 am_refl
  have yx := only y ey (ap_compat w yy am_refl am_refl nm)
  exact tie _ ((yx v).mp yv) vv

/-- The observation refers only to a blank on one shell. The equivalent
    statement on the right concerns the entire collection of inputs. -/
theorem thermal_single_peak_iff (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    (E' : X → Prop) (shell : RadialCell Q e o h q t) :
    SingleBlank Q e o L E' q ↔
      ∃ x m, RadiusPeak Q e o E' x m ∧ ro_positive Q e o m ∧ am_mul Q e o m t e ∧
        ∀ y, E' y → ap_value Q e o y y m → SameRow Q y x := by
  refine ⟨fun one => thermal_single_peak w ee kc lp two one shell,?_⟩
  rintro ⟨_,_,top,pm,mt,only⟩
  exact thermal_peak_single w ee kc lp shell top pm mt only

/-- Read the shell and recover its peak. The blank quadrance is
    the reciprocal compact form at the recovered maximum. -/
theorem thermal_single_read (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (one : SingleBlank Q e o L E' q) :
    ∃ x m t h b, RadialCell Q e o b q t ∧ RadiusPeak Q e o E' x m ∧
      ro_positive Q e o m ∧ am_mul Q e o m t e ∧ IntrinsicSum Q e m h ∧
      am_mul Q e o h q e ∧ ro_positive Q e o q ∧ ro_less Q e o q e := by
  have witness := one
  obtain ⟨z,⟨⟨u,read⟩,_⟩,_⟩ := witness
  obtain ⟨t,zz,_⟩ := ap_total w z z
  obtain ⟨b,et⟩ := (an_group w).reversible.toProbeSum.total e t
  have shell : RadialCell Q e o b q t :=
    ⟨z,u,(shell_equations (m:=o) w zz).1.mpr et,zz,read⟩
  obtain ⟨x,m,top,pm,mt,_⟩ := (thermal_single_peak_iff w ee kc lp two E' shell).mp one
  obtain ⟨h,mb,_⟩ := am_total w (ad_axis w mt) b
  have em := an_swap w (ag_distrib w et (am_one_right w (ad_axis w mt)) mt mb)
  have hq := am_compose w mb (thermal_cell_read w shell).2.2.2.2.1 mt
  have pq := inverse_positive w (ro_rise w (ro_unit w).1 pm em) hq
  have qh := am_reverse w hq
  exact ⟨x,m,t,h,b,shell,top,pm,mt,em,hq,pq,
    (ro_dilate w pq (am_one_right w (ad_axis w qh)) qh).mp ⟨m,pm,em⟩⟩

#print axioms thermal_peak_single
#print axioms thermal_single_peak_iff
#print axioms thermal_single_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
