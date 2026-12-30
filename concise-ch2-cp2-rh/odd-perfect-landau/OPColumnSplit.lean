import OPLegBounds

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

/-- A positive divisor of the unit column has two signed
    coordinates. The common generator provides them directly. -/
theorem op_column_squares (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : rc_count Q e o p) (pn : CountDvd Q e o p n) : SignedSquares Q e o p := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_real w hi (.inl hp)) hz
  exact (gaussian_norm_squares w hi).mp ⟨g,gen.1,op_lift w hi hx xi zn hp gen pn⟩

/-- If the least image has a unit cofactor, it is the image of
    the whole norm. Otherwise it and its cofactor both split
    into squares on the very same column. -/
theorem op_column_split (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCover Q e o n ∨
      ∃ p q, rc_count Q e o p ∧ (¬ SameRow Q p e) ∧ CountCover Q e o p ∧
        rc_count Q e o q ∧ (¬ SameRow Q q e) ∧ am_mul Q e o p q n ∧
        SignedSquares Q e o p ∧ SignedSquares Q e o q := by
  have ha := count_mul w hx hx xx
  have hn := rc_succ ha ae
  have nn := roc_live w ha ae
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨p,hp,_,⟨q,hq,pq⟩,cover,_⟩ := op_first_image w hn nn ne
  rcases hs_row_cases w q e with qe|nq
  · have np := am_congr w pq (am_one_right w (cd_axis w hp)) am_refl qe
    refine .inl ⟨count_image_inside w hn,fun full => ne ((count_image_top w hn).mp full),?_⟩
    intro d hd sub
    rcases cover.2.2 d hd (fun {_} hit => sub (cd_move w hit (am_rev np) am_refl)) with back|top
    · exact .inl (fun {_} hit => cd_move w (back hit) (am_rev np) am_refl)
    exact .inr top
  have pe : ¬ SameRow Q p e := fun eq => cover.2.1 ((count_image_top w hp).mpr eq)
  exact .inr ⟨p,q,hp,pe,cover,hq,nq,pq,op_column_squares w hx xx ae hp ⟨q,hq,pq⟩,
    op_column_squares w hx xx ae hq ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩⟩

#print axioms op_column_squares
#print axioms op_column_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
