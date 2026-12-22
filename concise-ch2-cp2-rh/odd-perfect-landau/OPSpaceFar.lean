import OPSpaceChoose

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

/-- A mark above the norm at b can only arise at a later count. -/
theorem op_space_above {B : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hx : rc_count Q e o x)
    (bb : am_mul Q e o b b a) (be : IntrinsicSum Q a e B) (le : Within Q e o B v)
    (hp : CountPrime Q e o p) (vp : Smaller Q e o v p) (hq : rc_count Q e o q)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) (pq : am_mul Q e o p q n) :
    Smaller Q e o b x := by
  have pn := divisor_within w hp.1 (roc_live w (count_mul w hx hx xx) ce) ⟨q,hq,pq⟩
  exact (op_bound w hx hb).resolve_left fun xb =>
    read_no_back w vp (within_trans w pn (within_trans w
      (op_limit_add w (op_mul_limits w hb hx xb xb xx bb)
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ ce be) le))

/-- The step can be fixed before the requested lower row. -/
theorem op_space_far {F B : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hf : rc_count Q e o F) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (bb : am_mul Q e o b b a) (be : IntrinsicSum Q a e B) (le : Within Q e o B v)
    (hq : rc_count Q e o q) (hit : OPNestHit Q e o F k v p q) :
    OPNestRead Q e o d b p q := by
  obtain ⟨hp,vp,i,x,c,n,band,fi,xx,ce,pq⟩ := hit
  have hx := count_mul w hf band.1 fi
  have xp := op_limit_strict w hx hp.1 (within_trans w (op_within_mul w hf band.2.2 fi fk) uv) vp
  exact ⟨hp,hq,x,c,n,hx,op_space_above w hb hx bb be le hp vp hq xx ce pq,
    cd_trans w df ⟨i,band.1,fi⟩,xp,xx,ce,pq⟩

#print axioms op_space_above
#print axioms op_space_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
