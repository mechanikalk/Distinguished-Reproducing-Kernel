import ThermalReportFamily
import ThermalExponent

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

/-- A positive count power of a diagonal above the unit is at
    least that diagonal. No comparison with an external count. -/
theorem thermal_power_base_le (w : rw_marked Q e o f M D P)
    (ed : ro_less Q e o e d) (dg : rpow_at Q e o d g F)
    (ng : ¬ SameRow Q g o) : RadialLe Q e o d F := by
  have cg := rpow_count dg
  obtain ⟨i,ci,ei⟩ := thermal_count_before w cg ⟨roc_nonnegative w cg,ng⟩
  have one := rpow_one w dg.1
  rcases ro_cases w i with io|ni
  · exact thermal_le_same w (rpow_congr w one dg am_refl ((rc_add_zero w io).mp ei))
  exact thermal_weak (rpow_increasing w ed one dg ⟨i,⟨roc_nonnegative w ci,ni⟩,ei⟩)

/-- If d exceeds the square of Y divided by the tolerance, the
    first transported term RY is below the tolerance. Use the
    identity R² d^(a-2b)=1 directly, at the supplied step. -/
theorem thermal_far_transfer (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (ph : ro_positive Q e o h) (pj : ro_positive Q e o j)
    (hj : am_mul Q e o h j Y) (jj : am_mul Q e o j j t)
    (kd : K x x d) (ed : ro_less Q e o e d) (td : ro_less Q e o t d)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (rz : am_mul Q e o R Y z) : ro_less Q e o z h := by
  obtain ⟨_,_,d',_,_,_,_,E,_,_,p,_,v,rx,_,px,_,_,_,_,db,_,_,pa,ve,_,_⟩ := step
  have eq := ac_compact_unique w ((k' _ _ _).mp kd) ((k' _ _ _).mp rx.2.2.1)
  have db' := rpow_base w db (am_rev eq)
  have cb := rpow_count db
  obtain ⟨g,cg,ng,plus⟩ := (roc_gap w (count_add w cb cb bb) (rpow_count pa)).mp low
  obtain ⟨pp,m,pm,md⟩ := (thermal_amplitude w k' kd).2 _ px
  have pg := thermal_factor_power w pm md bb plus cg db' pa ve
  have pr := rpow_positive w pp pg
  obtain ⟨F,_,dg,_⟩ := rpow_total w db'.1 cg
  obtain ⟨c,rr,_⟩ := am_total w (rpow_axis w pg) R
  have cf := (rpow_product w md ((rpow_product w pm pg pg).mpr rr) dg).mp (rpow_unit w cg)
  obtain ⟨u,ru,_⟩ := am_total w (rpow_axis w pg) j
  obtain ⟨i,uu,_⟩ := am_total w (am_closed w ru (ad_axis w jj)) u
  have ct := aq_quad w ru ru rr jj uu
  have tf := thermal_strict_weak w td (thermal_power_base_le w ed dg ng)
  have ie := (ro_dilate w (ro_times w pr pr rr) ct cf).mp tf
  have ue := (thermal_square_lt w (ro_times w pr pj ru) uu).mpr ie
  exact (ro_dilate w ph (raq_cross w ru hj rz) (am_one_right w (ad_axis w hj))).mp ue

#print axioms thermal_power_base_le
#print axioms thermal_far_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
