import OPCapBeyond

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

/-- A prime beyond the scaled upper endpoint exceeds every scaled input.
    The same scale takes the cofactor back within the original input. -/
theorem op_log_read {R Z : X} (w : rw_marked Q e o f M D P)
    (hR : rc_count Q e o R) (ru : am_mul Q e o R u v) (ud : Within Q e o u Z)
    (hp : CountPrime Q e o p) (vp : Smaller Q e o v p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xu : Within Q e o x u)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    ∃ y z, am_mul Q e o R x y ∧ Smaller Q e o y p ∧ am_mul Q e o R q z ∧
      Within Q e o z x ∧ Within Q e o x Z := by
  obtain ⟨y,hy,rx⟩ := cd_mul w hR hx
  obtain ⟨z,_,rq⟩ := cd_mul w hR hq
  have yp := op_limit_strict w hy hp.1 (op_within_mul w hR xu rx ru) vp
  exact ⟨y,z,rx,yp,rq,op_wide_ratio w hx nx xx ae hR rx yp hq pq rq,within_trans w xu ud⟩

#print axioms op_log_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
