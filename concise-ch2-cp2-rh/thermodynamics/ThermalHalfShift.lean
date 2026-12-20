import ThermalExcessPair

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

/-- A second trial can suppress the second channel exactly
    at a half shift. This test requires a nonzero shift because
    every quadratic report agrees at the origin. -/
theorem thermal_half_shift (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (pw : ro_positive Q e o W)
    (xw : IntrinsicSum Q x W E) (rw : am_mul Q e o r W j) (nj : IntrinsicSum Q N j i)
    (nv : ¬ SameRow Q v o) (fit : ShiftFit Q e o v E N R) :
    ShiftFit Q e o v x i R ↔ IntrinsicSum Q v v e := by
  have aw := am_star_axis w (ro_self w pw.1)
  obtain ⟨t,vn,vt,ep,vq,vu,eu⟩ := fit
  obtain ⟨b,vi,_⟩ := am_total w (ad_axis w ep) i
  obtain ⟨z,vj,_⟩ := am_total w (ad_axis w ep) j
  have tz := ag_distrib w nj ep vj vi
  have wz : IntrinsicSum Q v v e ↔ SameRow Q z W := by
    obtain ⟨d,vv⟩ := (an_group w).reversible.toProbeSum.total v v
    have rv := thermal_twice w two vv
    have dw := am_compose w (aq_comm w rv (ad_axis w ep)) rw vj
    exact ⟨fun ve => am_congr w dw am_one_left ((an_group w).single vv ve) am_refl,
      fun zw => (ag_rows w am_refl am_refl ((am_cancel w pw.2 (aq_comm w dw aw)
        (am_one_right w aw)).mpr zw)).mp vv⟩
  constructor
  · intro hit
    obtain ⟨c,d,h,vc,vd,ec,xd⟩ := thermal_fit_sum w nv (E:=E) (N:=N) ⟨t,vn,vt,ep,vq,vu,eu⟩ hit
    have cd := (ag_rows w (am_congr w ep vc am_refl am_refl)
      am_refl (am_congr w vi vd am_refl am_refl)).mp tz
    exact wz.mpr ((an_group w).cancel cd (az_difference w ec xd xw) am_refl)
  intro ve
  have wt := (ag_rows w (wz.mp ve) am_refl am_refl).mp (an_swap w tz)
  exact ⟨b,vn,vt,vi,az_rotate w xw wt vq,vu,eu⟩

#print axioms thermal_half_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
