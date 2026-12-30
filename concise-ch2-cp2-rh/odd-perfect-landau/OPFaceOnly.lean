import OPFaceClass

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

/-- Every point on this Gaussian norm has the class of the
    original point or its adjoint. -/
def OPTwoFaces (Q : X → X → Prop) (e o i z t : X) : Prop :=
  ∀ u n, Gaussian Q e o i u → NormAt Q e o z n → NormAt Q e o u n →
    Associate Q e o i z u ∨ Associate Q e o i t u

/-- The original point reads the entire norm. Its adjoint
    reads the unit. These are distinct at a positive input. -/
theorem op_face_ends (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) :
    OPFaceRead Q e o i z z n ∧ OPFaceRead Q e o i z t e := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have zz := divides_self w hi hz
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_star w hi hz zt) hz
  have unit := op_face_separate w hi two hx xx ae dx xi zt gen.1 gen.2.2.1 gen.2.1
  exact ⟨⟨z,⟨hz,zz,zz,fun _ _ sz _ => sz⟩,zn⟩,g,gen,unit_norm w hi unit⟩

/-- At a positive even input the two faces exhaust all classes
    exactly when the norm image is immediate. -/
theorem op_face_only (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) :
    (¬ Associate Q e o i z t) ∧ (CountCover Q e o n ↔ OPTwoFaces Q e o i z t) := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have ht := gaussian_star w hi hz zt
  have tn := op_face_norm_star w zn zt
  obtain ⟨top,unit⟩ := op_face_ends w hi two hx xx ae dx xi zt
  have hn := rc_succ (count_mul w hx hx xx) ae
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have classify {u v p q : X} (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n) (left : OPFaceRead Q e o i z u p)
    (right : OPFaceRead Q e o i z v q) : SameRow Q p q ↔ Associate Q e o i u v :=
    op_face_class w hi two hx xx ae dx xi zt hu un hv vn left right
  refine ⟨fun assoc => ne ((classify hz zn ht tn top unit).mpr assoc),?_⟩
  constructor
  · intro cover u m hu zm um
    have un := row_norm_transport w um (norm_unique w zm zn)
    obtain ⟨p,hp,g,gen,gp⟩ := op_face_read w hi hz hu
    have read : OPFaceRead Q e o i z u p := ⟨g,gen,gp⟩
    have pn := op_norm_dvd w hi gen.2.1 gp un
    rcases cover.2.2 p hp ((count_image_order w hn).mp pn) with back|full
    · exact .inl ((classify hz zn hu un top read).mp (cd_antisymm w (back (cd_self w hp)) pn))
    exact .inr ((classify ht tn hu un unit read).mp (am_rev ((count_image_top w hp).mp full)))
  intro only
  refine ⟨count_image_inside w hn,fun full => ne ((count_image_top w hn).mp full),?_⟩
  intro p hp sub
  obtain ⟨q,hq,pq⟩ := (count_image_order w hn).mpr sub
  obtain ⟨u,hu,un,read,_⟩ := op_face_realize w hi two hx xx ae dx xi zt hp hq pq
  rcases only u n hu zn un with first|second
  · have np := (classify hz zn hu un top read).mpr first
    exact .inl ((count_image_order w hp).mp (cd_move w (cd_self w hn) am_refl np))
  exact .inr ((count_image_top w hp).mpr (am_rev ((classify ht tn hu un unit read).mpr second)))

#print axioms OPTwoFaces
#print axioms op_face_ends
#print axioms op_face_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
