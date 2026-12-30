import AbcPerPrime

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

/-- If the extra multiplier u costs at most B times the radical,
    take the comparison at twice the index and absorb that radical.
    The new multiplier B*b is common whenever B and b are. -/
theorem abc_spend_one (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hu : rc_count Q e o u) (dr : am_mul Q e o d r v) (uv : Within Q e o u v)
    (ub : am_mul Q e o u b s) (db : am_mul Q e o d b h)
    (kj : IntrinsicSum Q k k j) (bound : AbcEstimate Q e o c r j s) :
    AbcEstimate Q e o c r k h := by
  rintro x y z ⟨cx,⟨l,kl,ry⟩,hy⟩
  have hx := abc_power_count w hc cx
  have hy' := abc_power_count w hr ry
  have hh := count_mul w hd hb db
  have nh := aq_live w db nd nb
  have hz := count_mul w hh hy' hy
  have nz := aq_live w hy nh (abc_power_live w hr nr ry)
  obtain ⟨L,jL⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨t,_,rk,_⟩ := rpow_total w (cd_axis w hr) (rpow_count cx)
  have ht := abc_power_count w hr rk
  obtain ⟨p,hp,yt⟩ := cd_mul w hy' ht
  obtain ⟨q,hq,bp⟩ := cd_mul w hb hp
  obtain ⟨m,_,um⟩ := cd_mul w hu hq
  obtain ⟨X',_,xx⟩ := cd_mul w hx hx
  have rp := rpow_add w ry rk (an_swap w (az_rotate w kj kl jL)) yt
  have xm := bound X' p m ⟨rpow_add w cx cx kj xx,⟨L,jL,rp⟩,am_compose w ub bp um⟩
  obtain ⟨Y,hY,yy⟩ := cd_mul w hy' hy'
  have pr := am_compose w yt (aq_comm w ((rpow_step w rk kl).mp ry) (cd_axis w ht)) yy
  obtain ⟨g,_,hg⟩ := cd_mul w hh hY
  have vq := aq_quad w db (aq_comm w pr (cd_axis w hr)) dr bp hg
  have mg := abc_mul_mono w hu hq uv (abc_within_self w q) um vq
  obtain ⟨H,_,hH⟩ := cd_mul w hh hh
  obtain ⟨Z,_,zz⟩ := cd_mul w hz hz
  have gZ := abc_mul_mono w hh hY (count_square_bound w hh hH) (abc_within_self w Y) hg
    (aq_quad w hy hy hH yy zz)
  refine (abc_order w hx hz).resolve_right ?_
  intro zx
  obtain ⟨two,succ⟩ := (an_group w).reversible.toProbeSum.total e e
  have ZX := abc_power_strict w hz nz hx (abc_power_live w hc nc cx) zx
    (roc_live w (count_one w) succ) (rpow_succ (rpow_one w (cd_axis w hz)) succ zz)
    (rpow_succ (rpow_one w (cd_axis w hx)) succ xx)
  exact read_no_back w ZX (within_trans w xm (within_trans w mg gZ))

#print axioms abc_spend_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
