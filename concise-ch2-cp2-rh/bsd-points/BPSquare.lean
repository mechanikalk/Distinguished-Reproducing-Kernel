import BPThree
import BPCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a n q j k r s : X}

/-- A rational square root of the distance product would give a
    rational square root of three after division by the doubled unit. -/
theorem bp_nonsquare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (ra : ZRational Q e o a) (aa : am_mul Q e o a a k) : False := by
  have rn := ad_axis w nn
  have live := ri_two_live w two
  obtain ⟨x,xn⟩ := ap_divide w rn (zr_axis w ra) live
  have nx := aq_comm w xn rn
  have rx := bp_div w (zr_whole w (.inl (rc_succ (count_one w) two))) ra live nx
  obtain ⟨b,xx,_⟩ := am_total w (ad_axis w xn) x
  have jb := aq_quad w nx nx nn xx aa
  have jq := aq_comm w qj (am_closed w nn rn)
  have bq := (am_cancel w (aq_live w nn live live) jb jq).mpr am_refl
  exact bp_three w two three rx (am_move w xx am_refl am_refl bq)

/-- The two distances cannot coincide when the first is rational.
    Nor can both have rational square roots, since their product
    would then be the square of the product of those roots. -/
theorem bp_separate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rs : am_mul Q e o r s k) (rr : ZRational Q e o r) :
    ¬ SameRow Q r s ∧ ¬ ∃ x y, ZRational Q e o x ∧ ZRational Q e o y ∧
      am_mul Q e o x x r ∧ am_mul Q e o y y s := by
  constructor
  · intro same
    exact bp_nonsquare w two three nn qj rr (am_move w rs am_refl (am_rev same) am_refl)
  rintro ⟨x,y,rx,ry,xx,yy⟩
  obtain ⟨a,xy,_⟩ := am_total w (ad_axis w xx) y
  exact bp_nonsquare w two three nn qj (zr_mul w rx ry xy) (aq_quad w xx yy xy xy rs)

#print axioms bp_nonsquare
#print axioms bp_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
