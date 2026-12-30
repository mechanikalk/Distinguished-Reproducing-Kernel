import OPDoubleBand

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

theorem op_double_band_range (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (dn : Within Q e o d n)
    (nn : am_mul Q e o n n a) (ae : IntrinsicSum Q a e m)
    (dz : am_mul Q e o d n z) : Within Q e o z m :=
  op_target_bound w hn dn dz nn ⟨e,count_one w,ae⟩

/-- For an input through twice n, the norm is bounded by five times
    the norm at n. The coefficient comes from the first possible
    nonunit cofactor for an even input. -/
theorem op_double_band_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (ae : IntrinsicSum Q a e m)
    (dz : am_mul Q e o d n z) (hx : rc_count Q e o x) (xz : Within Q e o x z)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s)
    (gm : am_mul Q e o g m u) : Within Q e o s u := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have ha := count_mul w hn hn nn
  have hz := count_mul w hd hn dz
  obtain ⟨r,_,zz⟩ := cd_mul w hz hz
  have la := aq_quad w dz dz (op_four w two three four) nn zz
  obtain ⟨b,_,lm⟩ := cd_mul w hl (rc_succ ha ae)
  have bm := ad_right w (an_group w) five lm am_one_left gm
  have cb := within_trans w (op_double_band_square w hx hz xz xx zz)
    (op_within_mul w hl ⟨e,count_one w,ae⟩ la lm)
  obtain ⟨y,be⟩ := (an_group w).reversible.toProbeSum.total b e
  exact within_trans w ((op_shift w (an_swap w ce) (an_swap w be)).mpr cb)
    ((op_shift w be bm).mpr ⟨a,ha,an_swap w ae⟩)

#print axioms op_double_band_range
#print axioms op_double_band_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
