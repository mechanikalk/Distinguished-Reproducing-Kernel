import OPOrbitUnitStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Since x=hr has successor U, every power of x has one of the
    two unit signs modulo U. The next power is (xA)h^k, so the
    same alternative holds for (h+q)h^k. -/
theorem op_orbit_unit_sign {A H U : X} (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hq : CountPrime Q e o q) (hh : rc_count Q e o h)
    (pow : rpow_at Q e o r k A) (xr : am_mul Q e o h r x)
    (xe : IntrinsicSum Q x e U) (xa : am_mul Q e o x A v)
    (ht : IntrinsicSum Q h q t) (vt : CongruentCount Q e o U v t)
    (hk : rpow_at Q e o h k H) (th : am_mul Q e o t H s)
    (se : IntrinsicSum Q s e z) : Within Q e o U z := by
  have one := count_one w
  have hx := count_mul w hh hr xr
  have hU := rc_succ hx xe
  have nU := roc_live w hx xe
  have hH := op_period_power_count w hh hk
  have hA := op_period_power_count w hr pow
  have ht' := count_add w hh hq.1 ht
  have hs := count_mul w ht' hH th
  have ne : ¬ SameRow Q s e := by
    intro eq
    have te := (factor_one w ht' hH (am_move w th am_refl am_refl eq)).1
    obtain ⟨j,hj,je⟩ := (rc_cases hq.1).resolve_left hq.2.1
    have qe := count_bound_antisymm w
      (show Within Q e o q e from ⟨h,hh,(ag_rows w am_refl am_refl te).mp (an_swap w ht)⟩)
      ⟨j,hj,an_swap w je⟩
    exact hq.2.2.1 qe
  obtain ⟨u,_,ha⟩ := cd_mul w hH hA
  obtain ⟨b,_,vh⟩ := cd_mul w (count_mul w hx hA xa) hH
  have xu := op_reassociate w xa (aq_comm w ha (cd_axis w hA)) vh
  have bs := residue_mul_right w hU nU vt hH vh th
  apply op_cap_signed w hU hs one se ne
  rcases op_cap_return_sign w hU nU hx xe (cd_self w hU)
      ((rpow_product w xr hk pow).mpr ha) xu with ⟨_,c,be,uc⟩|⟨_,be⟩
  · exact .inr ⟨z,se,residue_dvd_transport w hU (residue_add_right w hU nU bs one be se) uc⟩
  exact .inl (residue_trans w hU (residue_symm bs) be)

#print axioms op_orbit_unit_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
