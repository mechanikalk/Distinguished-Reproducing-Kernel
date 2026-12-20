import ThermalHalfShift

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

/-- Realize an excess and its multiplier as the radius squared
    and form diagonal of an actual point. Read the quadrance and
    spread at that very point. -/
theorem thermal_excess_shell (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pp : ro_positive Q e o p) (ep : IntrinsicSum Q e p h) :
    ∃ x a t d c j, ShellRow Q e o K L x h t d c j ∧
      ap_value Q e o x x p ∧ hs_read Q e o true e x e o a t ∧ IntrinsicSum Q a t e ∧
      am_mul Q e o h a p ∧ am_mul Q e o h t e ∧ ro_positive Q e o a := by
  obtain ⟨x,hx⟩ := (shell_compact_range w).mpr ⟨p,ep,pp.1⟩
  obtain ⟨g,xg,_⟩ := ap_total w x x
  have gp := (an_group w).cancel ((shell_equations (m:=o) w xg).1.mp hx) ep am_refl
  have xp := ap_compat w xg am_refl am_refl gp
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨_,t,c,j,⟨_,⟨a,read⟩,_,dt,resp⟩,_⟩ := thermal_probe w k' l' kd
  obtain ⟨nh,at',ht,ha⟩ := (zonal_coordinate (sign:=true) w xp am_refl ep).mp read
  have aa := az_diff_axis w (ad_axis w (am_reverse w ht)) am_unit (an_swap w at')
  have pa := ro_quot w (compact_positive w hx).1 pp.1 nh (aq_comm w ha aa)
  exact ⟨x,a,t,d,c,j,⟨hx,⟨a,read⟩,kd,dt,resp⟩,xp,read,at',ha,ht,
    pa,fun zero => pp.2 ((am_zero w ha).mpr (.inr zero))⟩

/-- The first quadrance is twice T. Two copies of the first
    quadrance are three copies of the second. Both comparisons
    use the unit from the original measurement. -/
theorem thermal_channel_quadrances (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (pw : ro_positive Q e o W)
    (pb : ro_positive Q e o b)
    (tx : am_mul Q e o T x u) (tw : am_mul Q e o T W v)
    (ru : am_mul Q e o r u p) (rv : am_mul Q e o r v C)
    (sb : am_mul Q e o s B C) (rb : am_mul Q e o r B q)
    (xa : am_mul Q e o x a p) (wb : am_mul Q e o W b q) :
    am_mul Q e o r T a ∧ ∃ g, am_mul Q e o r a g ∧ am_mul Q e o s b g := by
  obtain ⟨t,rt,_⟩ := am_total w (ad_axis w ru) T
  have ta := (am_cancel w px.2 (aq_comm w (am_compose w rt tx ru) (ad_axis w xa)) xa).mpr am_refl
  have ra := am_move w rt am_refl am_refl ta
  have aw := am_compose w ra tw rv
  obtain ⟨g,rg,_⟩ := am_total w (ad_axis w ru) a
  obtain ⟨i,si,_⟩ := am_total w (ad_axis w sb) b
  obtain ⟨h,rh,_⟩ := am_total w (ad_axis w ru) C
  have sq := raq_cross w rb sb rh
  have gw := am_compose w rg aw rh
  have iw := am_compose w si (aq_comm w wb (am_star_axis w (ro_self w pb.1))) sq
  have ig := (am_cancel w pw.2 (aq_comm w iw (ad_axis w wb)) (aq_comm w gw (ad_axis w wb))).mpr am_refl
  exact ⟨ra,g,rg,am_move w si am_refl am_refl ig⟩

#print axioms thermal_excess_shell
#print axioms thermal_channel_quadrances
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
