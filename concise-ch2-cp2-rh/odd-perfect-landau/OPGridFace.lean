import OPGridFaceJoint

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
variable {A B C E : X}

/-- A collision on either face puts p in the squared distance. -/
theorem op_grid_face (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (rr : am_mul Q e o r r g) (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (gapx : OPGridGap Q a c x) (gapy : OPGridGap Q b d y)
    (xx : am_mul Q e o x x h) (yy : am_mul Q e o y y m) (sum : IntrinsicSum Q h m u)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ra : am_mul Q e o r a k) (rc : am_mul Q e o r c l)
    (bk : IntrinsicSum Q b k C) (dl : IntrinsicSum Q d l E)
    (either : CongruentCount Q e o p A B ∨ CongruentCount Q e o p C E) :
    CountDvd Q e o p u := by
  rcases either with ab|ce
  · exact op_grid_face_norm w hp hr rr ge root hx hy gapx gapy xx yy sum rb rd ai cj ab
  exact op_grid_face_norm w hp hr rr ge root hy hx gapy gapx yy xx (an_swap w sum) ra rc bk dl ce

/-- A collision on both faces puts p in each coordinate gap.
    Each squared term therefore supplies two copies of p. -/
theorem op_grid_face_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e v) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p v)
    (pp : am_mul Q e o p p q) (hr : rc_count Q e o r)
    (rr : am_mul Q e o r r g) (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (gapx : OPGridGap Q a c x) (gapy : OPGridGap Q b d y)
    (xx : am_mul Q e o x x h) (yy : am_mul Q e o y y m) (sum : IntrinsicSum Q h m u)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ra : am_mul Q e o r a k) (rc : am_mul Q e o r c l)
    (bk : IntrinsicSum Q b k C) (dl : IntrinsicSum Q d l E)
    (ab : CongruentCount Q e o p A B) (ce : CongruentCount Q e o p C E) :
    CountDvd Q e o q u := by
  have px := op_grid_face_coordinate w two hp odd hr rr ge root hx hy gapx gapy
    rb rd ai cj ra rc bk dl ab ce
  have py := op_grid_face_coordinate w two hp odd hr rr ge root hy hx gapy gapx
    ra rc bk dl rb rd ai cj ce ab
  exact cd_add w (op_pair_dvd w hp.1 hx px px pp xx) (op_pair_dvd w hp.1 hy py py pp yy) sum

#print axioms op_grid_face
#print axioms op_grid_face_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
