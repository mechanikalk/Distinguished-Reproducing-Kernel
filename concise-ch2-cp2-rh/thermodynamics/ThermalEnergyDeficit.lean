import ThermalExchangeReturn
import ThermalCellReturn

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

/-- On either measured face, twice the energy plus three times the
    shell total is exactly twice the first squared radius. All three
    readings are taken at the same count ratio. -/
theorem thermal_energy_deficit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (atb : am_mul Q e o a T b) (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (pm : SameRow Q p m) (xw : IntrinsicSum Q x W E) (te : am_mul Q e o T E U) :
    ∃ Z i j h, ShellTotal Q e o K L a b G₁ G₂ Z ∧
      ro_positive Q e o Z ∧ ro_positive Q e o U ∧ ro_less Q e o U m ∧
      am_mul Q e o r U i ∧ am_mul Q e o s Z j ∧
      am_mul Q e o r m h ∧ IntrinsicSum Q i j h ∧ ro_less Q e o m i := by
  obtain ⟨T',Y,B,Z,x',W',E',_,U',atb',_,_,read,only,_,pb,pz,_,zb,_,_,channels,
    xw',_,te',_,_,pu,⟨t,i,yt,ru,st⟩,_⟩ := thermal_response w kc lp two three ca cb nb bd low
  obtain ⟨_,_,_,read',_,tot⟩ := thermal_cut_finite w kc lp ca cb nb bd low two three eu sg rw
  have total := (tot Z).mpr (am_rev ((only _ _ _).mp read').2.2)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,six,_⟩ := am_total w (ad_axis w sg) r
  obtain ⟨sy,rb,_⟩ := thermal_mass_radii w kc lp two three five six ca cb nb bd low atb geo read
  obtain ⟨_,_,_,_,_,_,sy',ex',rb',ew',_⟩ := channels
  obtain ⟨ex,ew,_⟩ := thermal_geometry_read w geo
  have xx := (an_group w).single ((ag_rows w am_refl
    (am_congr w sy' sy am_refl am_refl) am_refl).mp ex') ex
  have ww := (an_group w).single ((ag_rows w am_refl
    (am_congr w rb' rb am_refl am_refl) am_refl).mp ew') ew
  have eq := (an_group w).single ((ag_rows w xx ww am_refl).mp xw') xw
  have pd := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bd
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pd) low)
  have uu := am_congr w te' te ((am_cancel w pa.2 atb' atb).mpr am_refl) eq
  have ri := am_move w ru am_refl uu am_refl
  obtain ⟨c,sb,_⟩ := am_total w (ad_axis w sg) B
  obtain ⟨j,sz,_⟩ := am_total w (ad_axis w sg) Z
  obtain ⟨v,yy⟩ := (an_group w).reversible.toProbeSum.total Y Y
  obtain ⟨h,sv,_⟩ := am_total w (ad_axis w sg) v
  have ym := am_move w sy am_refl am_refl pm
  have rh := thermal_twice w two (ag_distrib w yy ym ym sv)
  have add := ag_distrib w (thermal_regroup w yt (an_swap w zb) yy) st sz sv
  exact ⟨Z,i,j,h,total,pz,ro_pos_transfer w pu uu,
    (ro_dilate w pr ri rh).mpr ⟨j,ro_times w ps pz sz,add⟩,ri,sz,rh,add,
    c,ro_times w ps pb sb,ag_distrib w yt ym sb st⟩

#print axioms thermal_energy_deficit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
