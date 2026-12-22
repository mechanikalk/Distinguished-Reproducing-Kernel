import OPNearThree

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

/-- Exchange the two successive exponents without changing
    the final count row. -/
theorem op_many_raise (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a)
    (ab : rpow_at Q e o a b x) (xc : rpow_at Q e o x c y)
    (ac : rpow_at Q e o a c z) : rpow_at Q e o z b y := by
  obtain ⟨j,_,bc⟩ := cd_mul w (rpow_count ab) (rpow_count xc)
  obtain ⟨u,_,zb,_⟩ := rpow_total w (cd_axis w (op_period_power_count w ha ac)) (rpow_count ab)
  have uy := rpow_congr w (op_iterated_power w ac zb (aq_comm w bc (cd_axis w (rpow_count xc))))
    (op_iterated_power w ab xc bc) am_refl am_refl
  exact rpow_move w zb am_refl am_refl uy

/-- If the last allowed mark is at most the cube of the grid
    side, deleting h of its square-sized rows costs at most
    the b-fold power of that side after cubing, when 18h ≤ b. -/
theorem op_many_delete {E W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nb : rpow_at Q e o n b z) (nt : rpow_at Q e o n t a)
    (hv : rc_count Q e o v) (va : Within Q e o v a) (vv : am_mul Q e o v v x)
    (uh : am_mul Q e o u h y) (yb : Within Q e o y b)
    (pow : rpow_at Q e o x h W) (hE : rc_count Q e o E)
    (ew : Within Q e o E W) (et : rpow_at Q e o E t r) : Within Q e o r z := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have ha := op_period_power_count w hn nt
  obtain ⟨c,_,aa⟩ := cd_mul w ha ha
  have ad := rpow_succ (rpow_one w (cd_axis w ha)) two aa
  have ns := op_iterated_power w nt ad six
  have hc := op_period_power_count w hn ns
  obtain ⟨g,_,ch,_⟩ := rpow_total w (cd_axis w hc) (rpow_count pow)
  obtain ⟨f',_,gt,_⟩ := rpow_total w (rpow_axis w ch) ht
  obtain ⟨l,_,ct,_⟩ := rpow_total w (cd_axis w hc) ht
  have ny := op_iterated_power w (op_iterated_power w ns ct eighteen)
    (op_many_raise w hc ch gt ct) uh
  have wg := op_pow_base w (count_mul w hv hv vv) pow ch
    (op_double_band_square w hv ha va vv aa)
  exact within_trans w (op_pow_base w hE et gt (within_trans w ew wg))
    (op_delete_pad w hn nn ny yb nb)

#print axioms op_many_raise
#print axioms op_many_delete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
