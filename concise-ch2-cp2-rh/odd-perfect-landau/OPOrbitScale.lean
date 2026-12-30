import OPOrbitSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Scaling r+b ≡ 2 by v keeps both summands on the same row of
    the modular comparison. -/
theorem op_orbit_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hz : CountPrime Q e o z)
    (rb : IntrinsicSum Q r b c) (cd' : CongruentCount Q e o z c d)
    (hv : rc_count Q e o v) (rv : am_mul Q e o r v p) (bv : am_mul Q e o b v q)
    (vv : IntrinsicSum Q v v l) (pq : IntrinsicSum Q p q m) :
    CongruentCount Q e o z l m := by
  have law := an_group w
  obtain ⟨s,_,cv⟩ := cd_mul w (residue_counts w hz.1 cd').1 hv
  have sm := law.single (ad_right w law rb rv bv cv) pq
  exact residue_mul_right w hz.1 hz.2.1 (residue_symm cd') hv
    ((ri_double w two).mpr vv) (am_move w cv am_refl am_refl sm)

/-- For R_i = t·r^i, the two translates R_(i+1) and R_(i+g)
    sum to twice R_i modulo z. No least representatives are needed. -/
theorem op_orbit_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hz : CountPrime Q e o z)
    (rb : IntrinsicSum Q r b c) (cd' : CongruentCount Q e o z c d)
    (hr : rc_count Q e o r) (rg : rpow_at Q e o r g b) (ri : rpow_at Q e o r i x)
    (ie : IntrinsicSum Q i e j) (ig : IntrinsicSum Q i g k)
    (rj : rpow_at Q e o r j y) (rk : rpow_at Q e o r k u)
    (ht : rc_count Q e o t) (tx : am_mul Q e o t x v)
    (ty : am_mul Q e o t y p) (tu : am_mul Q e o t u q)
    (vv : IntrinsicSum Q v v l) (pq : IntrinsicSum Q p q m) :
    CongruentCount Q e o z l m := by
  have hx := op_period_power_count w hr ri
  have hv := count_mul w ht hx tx
  have xr := aq_comm w ((rpow_step w ri ie).mp rj) (cd_axis w hx)
  have xb := (rpow_add_iff w ri rg ig).mp rk
  have rv := aq_comm w (am_compose w tx xr ty) (cd_axis w hr)
  have bv := aq_comm w (am_compose w tx xb tu) (rpow_axis w rg)
  exact op_orbit_step w two hz rb cd' hv rv bv vv pq

#print axioms op_orbit_step
#print axioms op_orbit_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
