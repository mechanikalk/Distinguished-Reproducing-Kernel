import ThermalModeRecord
import ThermalModeMaximum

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

/-- At a fixed ratio both squared radii are independent of the representatives
    of the measured shells. Use the two quadrances separately. -/
theorem thermal_second_same (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (one : ModeGeometry Q e o K L r s T x W p q A G N)
    (other : ModeGeometry Q e o K L r s S y z i j B H R)
    (eq : SameRow Q T S) : SameRow Q p i ∧ SameRow Q q j := by
  refine ⟨(thermal_mode_radius_order w two one other).2.1.mpr eq,?_⟩
  obtain ⟨a,b,_,_,u,_,v,_,_,_,_,_,_,rt,ra,sb,_,_,_,row,vv,read,_⟩ := one
  obtain ⟨c,d,_,_,l,_,t,_,_,_,_,_,_,rs,rc,sd,_,_,_,row',tt,read',_⟩ := other
  have cell : RadialCell Q e o W b q := ⟨v,u,row.1,vv,read⟩
  have cell' : RadialCell Q e o z d j := ⟨t,l,row'.1,tt,read'⟩
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  exact (thermal_cell_order w cell cell').2.mpr ((am_cancel w ps.2 sb sd).mpr
    (am_congr w ra rc am_refl (am_congr w rt rs am_refl eq)))

/-- For any calibrated reading, the two squared radii are 3Y and
    2B. Their product is six times the unnormalized total Z. -/
theorem thermal_mass_radii (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r g)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (atb : am_mul Q e o a T b)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (read : ModeReading Q e o K L a b Y B Z) :
    am_mul Q e o s Y p ∧ am_mul Q e o r B q ∧ am_mul Q e o g Z G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,only,_,_,_,yb,_⟩ :=
    thermal_response w k' l' two three ca cb nb bd low
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,atb',_,read',_,geo',sy,rb,_⟩ :=
    thermal_mode_record w k' l' two three five ca cb nb bd low
  have pd := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bd
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pd) low)
  obtain ⟨pi,qj⟩ := thermal_second_same w two three geo' geo
    ((am_cancel w pa.2 atb' atb).mpr am_refl)
  obtain ⟨y,t,z⟩ := (only _ _ _).mp read
  obtain ⟨y',t',_⟩ := (only _ _ _).mp read'
  have sp := am_move w sy am_refl (am_trans y' (am_rev y)) pi
  have rq := am_move w rb am_refl (am_trans t' (am_rev t)) qj
  have prod := (thermal_geometry_read w geo).2.2.2.1
  exact ⟨sp,rq,aq_quad w sp rq six (am_move w yb (am_rev y) (am_rev t) (am_rev z)) prod⟩

#print axioms thermal_second_same
#print axioms thermal_mass_radii
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
