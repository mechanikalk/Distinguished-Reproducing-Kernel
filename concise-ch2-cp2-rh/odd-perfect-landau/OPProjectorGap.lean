import OPProjectorStable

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

/-- Reflect the input in a prime above it. If the gap were at most
    the requested width, its norm would be too small for that prime. -/
theorem op_projector_gap (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (bb : am_mul Q e o b b s) (se : IntrinsicSum Q s e t)
    (hx : rc_count Q e o x) (tx : Within Q e o t x) (xb : IntrinsicSum Q x b j)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (pn : CountDvd Q e o p n) :
    Smaller Q e o j p := by
  apply (op_bound w hp.1 (count_add w hx hb xb)).resolve_left
  intro pj
  obtain ⟨y,hy,_,xy⟩ := id xp
  have yb := (op_shift w xy xb).mp pj
  obtain ⟨a,ha,yy⟩ := cd_mul w hy hy
  obtain ⟨z,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have pz := op_mirror w hp.1 hx hy xy xx ce yy ae pn
  obtain ⟨u,_,yu⟩ := cd_mul w hy hb
  have bound := within_trans w (op_within_mul w hy yb yy yu)
    (op_within_mul w hb yb (aq_comm w yu (cd_axis w hb)) bb)
  have zt := (op_shift w (an_swap w ae) (an_swap w se)).mpr bound
  exact read_no_back w xp (within_trans w (divisor_within w hp.1 (roc_live w ha ae) pz)
    (within_trans w zt tx))

#print axioms op_projector_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
