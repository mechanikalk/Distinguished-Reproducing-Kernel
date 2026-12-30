import ThermalShiftReading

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

/-- Reassociate a product in the direction needed to transport a
    change of count. -/
theorem thermal_reassociate (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (cx : am_mul Q e o c x z) :
    am_mul Q e o a y z := by
  obtain ⟨v,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bx cx ay))

/-- Recover the multiplier for one of the two modes. The same
    calculation works with each of the two measured rates. -/
theorem thermal_multiplier (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (py : ro_positive Q e o Y)
    (sn : am_mul Q e o s n m) (mk : IntrinsicSum Q m k i) (ky : am_mul Q e o k Y n) :
    ∃ p x, am_mul Q e o s Y p ∧ IntrinsicSum Q e p x ∧
      ro_positive Q e o x ∧ am_mul Q e o k x i := by
  obtain ⟨p,sy,_⟩ := am_total w (ad_axis w sn) Y
  obtain ⟨x,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨z,kx,_⟩ := am_total w (ad_axis w ky) x
  have km := raq_cross w sy ky sn
  have kz := ag_distrib w ep (am_one_right w (ad_axis w ky)) km kx
  exact ⟨p,x,sy,ep,ro_rise w (ro_unit w).1 (ro_times w ps py sy) ep,
    am_move w kx am_refl am_refl ((an_group w).single kz (an_swap w mk))⟩

/-- Compare the two readings kx=i and kY=n on the same unit.
    In the count ratio T, each mode satisfies 2Tx=3Y. -/
theorem thermal_mode_energy (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pt : ro_positive Q e o T)
    (py : ro_positive Q e o Y) (px : ro_positive Q e o x)
    (atb : am_mul Q e o a T b) (sa : am_mul Q e o s a i) (rb : am_mul Q e o r b n)
    (ky : am_mul Q e o k Y n) (kx : am_mul Q e o k x i) :
    ∃ u p, am_mul Q e o T x u ∧ ro_positive Q e o u ∧
      am_mul Q e o r u p ∧ am_mul Q e o s Y p := by
  have ra := ad_axis w atb
  have rx := am_star_axis w (ro_self w px.1)
  obtain ⟨u,tx,_⟩ := am_total w (am_star_axis w (ro_self w pt.1)) x
  obtain ⟨p,ru,_⟩ := am_total w (ad_axis w rb) u
  obtain ⟨q,sy,_⟩ := am_total w (ad_axis w sa) Y
  obtain ⟨d,nx,_⟩ := am_total w (am_closed w ky (am_star_axis w (ro_self w py.1))) x
  obtain ⟨z,yx,_⟩ := am_total w (am_star_axis w (ro_self w py.1)) x
  have iy := am_compose w kx (aq_comm w yx rx) (thermal_reassociate w ky yx nx)
  obtain ⟨l,bx,_⟩ := am_total w (am_closed w atb (ad_axis w tx)) x
  have au := thermal_reassociate w atb tx bx
  have ap := raq_cross w ru au (thermal_reassociate w rb bx nx)
  have aq := thermal_reassociate w (aq_comm w sa ra) sy iy
  have qp := (am_cancel w pa.2 aq ap).mpr am_refl
  exact ⟨u,p,tx,ro_times w pt px tx,ru,am_move w sy am_refl am_refl qp⟩

#print axioms thermal_reassociate
#print axioms thermal_multiplier
#print axioms thermal_mode_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
