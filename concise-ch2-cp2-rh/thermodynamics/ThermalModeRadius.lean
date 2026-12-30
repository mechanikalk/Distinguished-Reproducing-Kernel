import ThermalLawSample
import ThermalRetentionGrowth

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

/-- A strictly larger squared radius gives a strictly larger quadrance.
    The two positive spreads reverse order under inversion. -/
theorem thermal_cell_increase (w : rw_marked Q e o f M D P)
    (first : RadialCell Q e o x a p) (last : RadialCell Q e o y b q)
    (pq : ro_less Q e o p q) : ro_less Q e o a b := by
  obtain ⟨ex,_,t,xt,at'⟩ := (thermal_cell_iff w).mp first
  obtain ⟨ey,_,u,yu,bu⟩ := (thermal_cell_iff w).mp last
  have xy := (thermal_translate w ex ey).mp pq
  have pt := inverse_positive w (thermal_cell_read w first).1 xt
  obtain ⟨v,ty,_⟩ := am_total w (ad_axis w (am_reverse w xt)) y
  have ye := (ro_dilate w pt (am_reverse w xt) ty).mp xy
  obtain ⟨d,pd,ud⟩ := (ro_dilate w (thermal_cell_read w last).1
    yu (aq_comm w ty (ad_axis w yu))).mpr ye
  exact ⟨d,pd,az_difference w (an_swap w at') (an_swap w bu) ud⟩

/-- Order and equality are both reflected by the measurement. -/
theorem thermal_cell_order (w : rw_marked Q e o f M D P)
    (first : RadialCell Q e o x a p) (last : RadialCell Q e o y b q) :
    (ro_less Q e o p q ↔ ro_less Q e o a b) ∧ (SameRow Q p q ↔ SameRow Q a b) := by
  obtain ⟨ex,np,t,xt,at'⟩ := (thermal_cell_iff w).mp first
  obtain ⟨ey,nq,u,yu,bu⟩ := (thermal_cell_iff w).mp last
  have same : SameRow Q p q → SameRow Q a b := by
    intro eq
    have xy := (an_group w).single ((ag_rows w am_refl eq am_refl).mp ex) ey
    have yb : RadialCell Q e o x b q := (thermal_cell_iff w).mpr
      ⟨(ag_rows w am_refl am_refl (am_rev xy)).mp ey,nq,u,
        am_move w yu (am_rev xy) am_refl am_refl,bu⟩
    exact (thermal_cell_same w first yb).1
  have up := thermal_cell_increase w first last
  have down := thermal_cell_increase w last first
  refine ⟨⟨up,?_⟩,⟨same,?_⟩⟩
  · intro ab
    rcases ro_total w (ro_self w np) (ro_self w nq) with eq|pq|qp
    · exact False.elim (ro_strict w ab (same eq))
    · exact pq
    exact False.elim (ro_reverse w ab (down qp))
  intro eq
  rcases ro_total w (ro_self w np) (ro_self w nq) with hit|pq|qp
  · exact hit
  · exact False.elim (ro_strict w (up pq) eq)
  exact False.elim (ro_strict w (down qp) (am_rev eq))

/-- Determine which measured shell is outermost using both quadrances.
    The first mode is strictly outside the second at every positive ratio. -/
theorem thermal_outer_mode (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (pt : ro_positive Q e o T) :
    ro_positive Q e o q ∧ ro_less Q e o q p ∧
    ∃ a t, IntrinsicSum Q T T a ∧ IntrinsicSum Q a t e ∧
      am_mul Q e o x t e ∧ ro_positive Q e o t ∧ RadialCell Q e o x a p := by
  obtain ⟨ex,ew,_,_,_,px,pw,_,_,a,b,g,t,u,rt,ra,sb,at',xt,_,bu,wu,_⟩ :=
    thermal_geometry_read w geo
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pa := ro_times w pr pt rt
  obtain ⟨v,sa,_⟩ := am_total w (ad_axis w sb) a
  have ga := ad_right w (an_group w) three ra am_one_left sa
  have ba := (ro_dilate w ps sb sa).mpr ⟨a,pa,ga⟩
  have pg := ro_times w pr pa ra
  have pb := (ro_pos_iff w).mpr ((ro_dilate w ps
    (am_zero_right w (ad_axis w sb)) sb).mpr ((ro_pos_iff w).mp pg))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yy,_,_,zz,_⟩ := geo
  have first := (thermal_cell_iff w).mpr ⟨ex,ro_diag w yy,t,xt,at'⟩
  have second := (thermal_cell_iff w).mpr ⟨ew,ro_diag w zz,u,wu,bu⟩
  exact ⟨ro_times w pw pb (thermal_cell_read w second).2.2.2.2.1,
    (thermal_cell_order w second first).1.mpr ba,
    a,t,(ri_double w two).mp rt,at',xt,inverse_positive w px xt,first⟩

#print axioms thermal_cell_increase
#print axioms thermal_cell_order
#print axioms thermal_outer_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
