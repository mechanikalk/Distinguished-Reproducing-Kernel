import ThermalCoupledAt
import ThermalCalibration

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

/-- Read the quadrances directly from the two actual cells
    of a mode. The first squared radius fixes the first spread. -/
theorem thermal_mode_cuts (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (pair : ModeGeometry Q e o K L r s T h H m n A G N)
    (tt : IntrinsicSum Q T T q) :
    ∃ a g, RadialCell Q e o h q m ∧ RadialCell Q e o H a n ∧
      am_mul Q e o r q g ∧ am_mul Q e o s a g := by
  have ex := (thermal_geometry_read w pair).1
  obtain ⟨x,a,g,t,u,y,z,_,_,_,_,_,_,rt,rx,sa,left,yy,read,right,zz,second,_⟩ := pair
  have xq := am_congr w rt (thermal_twice w two tt) am_refl am_refl
  obtain ⟨_,xe,ht,_⟩ := (zonal_coordinate (sign:=true) w yy am_refl ex).mp read
  exact ⟨a,g,(thermal_cell_iff w).mpr
    ⟨ex,ro_diag w yy,t,ht,(ag_rows w xq am_refl am_refl).mp xe⟩,
    ⟨z,u,right.1,zz,second⟩,am_move w rx am_refl xq am_refl,sa⟩

/-- Three times the smaller reading is twice the larger. The
    difference is a third of the larger, with no division rule
    built into the choice of cell. -/
theorem thermal_channel_gap (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q r e s) (ps : ro_positive Q e o s)
    (rt : am_mul Q e o r t g) (sb : am_mul Q e o s b g)
    (su : am_mul Q e o s u t) :
    am_mul Q e o r u b ∧ IntrinsicSum Q b u t := by
  obtain ⟨_,ru,_⟩ := am_total w (ad_axis w rt) u
  have rb := am_move w ru am_refl am_refl
    ((am_cancel w ps.2 (raq_cross w ru su rt) sb).mpr am_refl)
  exact ⟨rb,ad_right w (an_group w) three rb am_one_left su⟩

#print axioms thermal_mode_cuts
#print axioms thermal_channel_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
