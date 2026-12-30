import ThermalCurvature
import ThermalGrowth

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

/-- Start at any actual compact entry. The matched response of the
    other face determines the same shell, including the case J=0. -/
theorem thermal_reading (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (compact : K x x d) :
    ∃ r h c q t m j y,
      ap_value Q e o x x r ∧ IntrinsicSum Q e r h ∧
      am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ K x x d ∧
      hs_read Q e o true e x e o q t ∧ IntrinsicSum Q q t e ∧
      am_mul Q e o h t e ∧ hs_cube Q e o t m ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o d m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d ∧
      am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      (∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j)) ∧
      (∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
        IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
        (SameRow Q g o ↔ SameRow Q x o)) ∧
      (∃ p, IntrinsicSum Q h p c ∧ am_mul Q e o h p j ∧
        (∀ z u, L z z d → ap_value Q e o u u e → ap_value Q e o u z o →
          TangentPair Q e o false z z z z p ∧ TangentPair Q e o false z z u u h ∧
          ∀ s, CurvatureTensor Q e o false z z z z u u s ↔ IntrinsicSum Q j s o) ∧
        ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j) ∧
      ∀ a, K a a x →
        ((∃ i, IntrinsicSum Q t i q ∧ ro_real_square Q e o i) ∧
          (SameRow Q t q ↔ SameRow Q a o)) ∧
        ((∃ i, IntrinsicSum Q c i j ∧ ro_real_square Q e o i) ∧
          (SameRow Q c j ↔ SameRow Q a o)) := by
  obtain ⟨q,t,read⟩ := radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  obtain ⟨h,plus,hd⟩ := (hs_compact w).mp ((k' _ _ _).mp compact)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have base := (shell_equations (m:=o) w xx).1.mp plus
  have ph := compact_positive w plus
  obtain ⟨_,qt,ht,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl base).mp read
  have rq := az_diff_axis w (ad_axis w (am_reverse w ht)) am_unit (an_swap w qt)
  have sq := ro_quot w ph.1 (ro_diag w xx) ph.2 (aq_comm w hq rq)
  obtain ⟨m,tm,_⟩ := denominator_cube w (ad_axis w (am_reverse w ht))
  have dm := zonal_cube_inverse w ht hd tm
  have pm := inverse_positive w (cube_positive w hd ph) dm
  obtain ⟨y,ball,yy,minus,partner,area⟩ := thermal_partner w l' sq
    (inverse_positive w ph ht) qt tm dm
  obtain ⟨c,hh,hc⟩ := hd
  obtain ⟨j,cr,cj,dq,mj,nj,lt,zero,uniq⟩ := thermal_balance w xx base hh hc hq dm
  refine ⟨r,h,c,q,t,m,j,y,xx,base,hh,hc,compact,read,qt,ht,tm,
    (zonal_metric_iff w read).mpr tm,(zonal_response_iff w read).mpr tm,
    pm,dm,ball,yy,minus,partner,area,cr,cj,dq,mj,nj,lt,zero,uniq,
    thermal_radius_step w xx base hh hc,
    thermal_curvature w l' ht qt yy partner ball base hq hh cr,?_⟩
  intro a aa
  obtain ⟨v,ev,nv,vz⟩ := thermal_output w k' aa xx
  obtain ⟨b,tb,_⟩ := am_total w (ad_axis w (am_reverse w ht)) r
  have tr := am_move w tb am_refl am_refl (am_rev
    (am_assoc w (am_reverse w ht) hq am_one_left tb))
  exact ⟨thermal_excess w (inverse_positive w ph ht) tr ev nv vz,
    thermal_excess w (ro_times w ph ph hh) cr ev nv vz⟩

#print axioms thermal_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
