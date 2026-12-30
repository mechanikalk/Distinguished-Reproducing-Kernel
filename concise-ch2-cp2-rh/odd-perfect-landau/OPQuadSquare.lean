import OPQuadTriple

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

/-- Every prime in v that misses p+1 remains after removing
    a single copy. Indeed m is a square and (p+1)v = 2m. -/
theorem op_quad_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (pv : am_mul Q e o p v s)
    (op' : ¬ CountDvd Q e o d p) (ov : ¬ CountDvd Q e o d v)
    (hq : rc_count Q e o q) (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z)
    (ht : CountPrime Q e o t) (td : ¬ CountDvd Q e o t d) (tq : ¬ CountDvd Q e o t q)
    (hi : rc_count Q e o i) (ti : am_mul Q e o t i v) : CountDvd Q e o t i := by
  have one := count_one w
  have hd := rc_succ one two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have os : ¬ CountDvd Q e o d s := fun ds =>
    ov ((count_euclid w pd hp.1 hv pv ds).resolve_left op')
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base odd).mp os
  have dm := (ri_double w two).mpr mm
  have tz := cd_trans w (show CountDvd Q e o t v from ⟨i,hi,ti⟩)
    ⟨q,hq,aq_comm w qv (cd_axis w hv)⟩
  have tm := (count_euclid w ht hd (count_read_counts w base.2).1 dm tz).resolve_left td
  obtain ⟨u,hu,tu⟩ := (count_euclid w ht hy hy yy tm).elim (fun h => h) (fun h => h)
  obtain ⟨n,_,tt⟩ := cd_mul w ht.1 ht.1
  obtain ⟨b,hb,uu⟩ := cd_mul w hu hu
  have nm : CountDvd Q e o n m := ⟨b,hb,aq_quad w tu tu tt uu yy⟩
  have nz := cd_trans w nm ⟨d,hd,aq_comm w dm (cd_axis w (count_read_counts w base.2).1)⟩
  obtain ⟨g,_,qi⟩ := cd_mul w hq hi
  obtain ⟨l,_,tq'⟩ := cd_mul w ht.1 hq
  have tg := op_reassociate w tq' qi (am_compose w (aq_comm w tq' (cd_axis w hq)) ti qv)
  exact (count_euclid w ht hq hi qi (op_unscale w ht.2.1 ht.1 tt tg nz)).resolve_left tq

#print axioms op_quad_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
