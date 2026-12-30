import OPGridLower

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

/-- A distance between count rows keeps both possible orientations. -/
def OPGridGap (Q : X → X → Prop) (x y g : X) : Prop :=
  IntrinsicSum Q x g y ∨ IntrinsicSum Q y g x

/-- When both coordinates increase, the change in the reading is x + ry. -/
theorem op_grid_face_same (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : IntrinsicSum Q a x c) (by' : IntrinsicSum Q b y d)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ry : am_mul Q e o r y s) (xs : IntrinsicSum Q x s t)
    (ab : CongruentCount Q e o p A B) : CountDvd Q e o p t :=
  residue_gap_dvd w hp.1 (count_add w hx (count_mul w hr hy ry) xs)
    (raq_medial w ax (ag_distrib w by' rb ry rd) ai xs cj) ab

/-- For opposite directions remove the common reading a + rd. -/
theorem op_grid_face_cross (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : IntrinsicSum Q a x c) (dy : IntrinsicSum Q d y b)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ry : am_mul Q e o r y s) (ab : CongruentCount Q e o p A B) :
    CongruentCount Q e o p x s := by
  obtain ⟨z,aj⟩ := (an_group w).reversible.toProbeSum.total a j
  have zs := bezout_translate w (ag_distrib w dy rd ry rb) aj ai
  have zx := bezout_translate w ax (an_swap w aj) (an_swap w cj)
  exact op_residue_remove w hp.1 hp.2.1 hx (count_mul w hr hy ry)
    (an_swap w zx) (an_swap w zs) (residue_symm ab)

theorem op_grid_face_gap (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (gapx : OPGridGap Q a c x) (gapy : OPGridGap Q b d y)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ry : am_mul Q e o r y s) (xs : IntrinsicSum Q x s t)
    (ab : CongruentCount Q e o p A B) :
    CountDvd Q e o p t ∨ CongruentCount Q e o p x s := by
  rcases gapx with ax|cx
  · rcases gapy with by'|dy
    · exact .inl (op_grid_face_same w hp hr hx hy ax by' rb rd ai cj ry xs ab)
    exact .inr (op_grid_face_cross w hp hr hx hy ax dy rb rd ai cj ry ab)
  rcases gapy with by'|dy
  · exact .inr (op_grid_face_cross w hp hr hx hy cx by' rd rb cj ai ry (residue_symm ab))
  exact .inl (op_grid_face_same w hp hr hx hy cx dy rd rb cj ai ry xs (residue_symm ab))

#print axioms OPGridGap
#print axioms op_grid_face_same
#print axioms op_grid_face_cross
#print axioms op_grid_face_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
