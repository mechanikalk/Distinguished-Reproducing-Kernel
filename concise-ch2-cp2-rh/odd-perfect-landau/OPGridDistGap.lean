import OPGridDistPoint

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

theorem op_grid_gap_move (w : rw_marked Q e o f M D P)
    (gap : OPGridGap Q a b x) (ac : SameRow Q a c) (bd : SameRow Q b d) :
    OPGridGap Q c d x := by
  rcases gap with ax|bx
  · exact .inl ((ag_rows w ac am_refl bd).mp ax)
  exact .inr ((ag_rows w bd am_refl ac).mp bx)

theorem op_grid_gap_zero (w : rw_marked Q e o f M D P)
    (gap : OPGridGap Q a b x) (xo : SameRow Q x o) : SameRow Q a b := by
  rcases gap with ax|bx
  · exact (rc_add_zero w xo).mp ax
  exact am_rev ((rc_add_zero w xo).mp bx)

/-- Reversing orientation is possible only at zero. -/
theorem op_grid_gap_unique (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (left : OPGridGap Q a b x) (right : OPGridGap Q a b y) : SameRow Q x y := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have turn : ∀ c d, IntrinsicSum Q c x d → IntrinsicSum Q d y c → SameRow Q x y := by
    intro c d cx dy
    have cd := count_bound_antisymm w (show Within Q e o c d from ⟨x,hx,cx⟩) ⟨y,hy,dy⟩
    exact am_trans (law.cancel cx (zero c).2 (am_rev cd)) (law.cancel (zero d).2 dy (am_rev cd))
  rcases left with ax|bx <;> rcases right with ay|by'
  · exact law.cancel ax ay am_refl
  · exact turn a b ax by'
  · exact turn b a bx ay
  exact law.cancel bx by' am_refl

/-- Either orientation keeps the gap below the side. -/
theorem op_grid_gap_small (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (am : Smaller Q e o a m) (bm : Smaller Q e o b m)
    (hx : rc_count Q e o x) (gap : OPGridGap Q a b x) : Smaller Q e o x m := by
  rcases gap with ax|bx
  · exact op_limit_strict w hx hm ⟨a,ha,an_swap w ax⟩ bm
  exact op_limit_strict w hx hm ⟨b,hb,an_swap w bx⟩ am

#print axioms op_grid_gap_move
#print axioms op_grid_gap_zero
#print axioms op_grid_gap_unique
#print axioms op_grid_gap_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
