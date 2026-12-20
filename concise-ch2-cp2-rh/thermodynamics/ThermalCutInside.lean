import ThermalCutFactors
import ThermalCooling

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

/-- A compact diagonal is strictly greater than the squared radius. -/
theorem thermal_cut_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (kd : K x x d) (xx : ap_value Q e o x x m) :
    ro_less Q e o m d := by
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  have em := (shell_equations (m:=o) w xx).1.mp hx
  have ph := compact_positive w hx
  have eh : RadialLe Q e o e h := ⟨m,ro_diag w xx,em⟩
  have hc' := thermal_le_scale w ph.1 eh (am_one_right w (ad_axis w hh)) hh
  have hd := thermal_le_trans w hc' (thermal_le_scale w ph.1 hc' hh hc)
  exact thermal_strict_weak w (roc_next w (an_swap w em)) hd

/-- If z is itself emitted, insert a step of diagonal c<2
    before the actual next output d=K(z,z). A product need not
    be an emission. Its radius lies strictly below that of d. -/
theorem thermal_cut_inside (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (cr : ro_less Q e o c r)
    (kz : K i i z) (kd : K z z d) (kg : K x x g) (dc : am_mul Q e o d c g) :
    ∃ m l, ap_value Q e o x x m ∧ ap_value Q e o d d l ∧ ro_less Q e o m l := by
  have rd := thermal_floor w k' two kz kd
  have pd := (ro_pos_iff w).mpr
    (ro_trans w ((ro_pos_iff w).mp (ro_rise w (ro_unit w).1 (ro_unit w) two)) rd)
  obtain ⟨m,xx,_⟩ := ap_total w x x
  obtain ⟨l,dd,_⟩ := am_total w (ad_axis w dc) d
  have gl := (ro_dilate w pd dc dd).mp (ro_trans w cr rd)
  exact ⟨m,l,xx,norm_pair_axis w (p:=d) (n:=l) ⟨d,ro_self w pd.1,dd⟩,
    ro_trans w (thermal_cut_diagonal w k' kg xx) gl⟩

#print axioms thermal_cut_diagonal
#print axioms thermal_cut_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
