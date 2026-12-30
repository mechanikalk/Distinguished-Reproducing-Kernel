import OPFaceOnly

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

/-- A nontrivial intermediate image gives a third class. This
    gives an actual point rather than a negation of exhaustiveness. -/
theorem op_face_split (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (miss : ¬ CountCover Q e o n) :
    ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
      (¬ Associate Q e o i z u) ∧ ¬ Associate Q e o i t u := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have ha := count_mul w hx hx xx
  have hn := rc_succ ha ae
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨p,hp,_,⟨q,hq,pq⟩,cover,_⟩ := op_first_image w hn (roc_live w ha ae) ne
  obtain ⟨u,hu,un,left,_⟩ := op_face_realize w hi two hx xx ae dx xi zt hp hq pq
  obtain ⟨top,unit⟩ := op_face_ends w hi two hx xx ae dx xi zt
  refine ⟨u,hu,un,?_,?_⟩
  · intro assoc
    have np := (op_face_class w hi two hx xx ae dx xi zt hz zn hu un top left).mpr assoc
    apply miss
    refine ⟨count_image_inside w hn,fun full => ne ((count_image_top w hn).mp full),?_⟩
    intro r hr sub
    rcases cover.2.2 r hr (fun {_} hit => sub (cd_move w hit (am_rev np) am_refl)) with back|full
    · exact .inl (fun {_} hit => cd_move w (back hit) (am_rev np) am_refl)
    exact .inr full
  intro assoc
  have ep := (op_face_class w hi two hx xx ae dx xi zt (gaussian_star w hi hz zt)
    (op_face_norm_star w zn zt) hu un unit left).mpr assoc
  exact cover.2.1 ((count_image_top w hp).mpr (am_rev ep))

/-- At a third class neither of the complementary readings can
    be the unit. Hence both exceed any common exclusion bound. -/
theorem op_face_deep (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hm : rc_count Q e o m)
    (avoid : ∀ p, rc_count Q e o p → Within Q e o p m → CountDvd Q e o p n → SameRow Q p e)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (zu : ¬ Associate Q e o i z u) (tu : ¬ Associate Q e o i t u)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i t u q) :
    Smaller Q e o m p ∧ Smaller Q e o m q := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨top,unit⟩ := op_face_ends w hi two hx xx ae dx xi zt
  have hp := op_face_count w hi left
  have hq := op_face_count w hi right
  have pq := op_face_product w hi two hx xx ae dx xi zt hu un left right
  constructor
  · apply (op_bound w hp hm).resolve_left
    intro pm
    have pe := avoid p hp pm ⟨q,hq,pq⟩
    exact tu ((op_face_class w hi two hx xx ae dx xi zt (gaussian_star w hi hz zt)
      (op_face_norm_star w zn zt) hu un unit left).mp (am_rev pe))
  apply (op_bound w hq hm).resolve_left
  intro qm
  have qe := avoid q hq qm ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩
  have np := am_congr w pq (am_one_right w (cd_axis w hp)) am_refl qe
  exact zu ((op_face_class w hi two hx xx ae dx xi zt hz zn hu un top left).mp np)

#print axioms op_face_split
#print axioms op_face_deep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
