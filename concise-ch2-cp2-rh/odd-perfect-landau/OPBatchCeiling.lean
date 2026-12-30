import OPPeakDistance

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

/-- If the final input is at most c, each factor in the product is
    bounded by c²+1. The same bound applies to every shorter scan. -/
theorem op_batch_ceiling_at (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (prod : OPBatch Q e o d o m u) (lim : Within Q e o x c)
    (dm : am_mul Q e o d m x) (cc : am_mul Q e o c c a)
    (ae : IntrinsicSum Q a e b) (pw : rpow_at Q e o b m v) :
    Within Q e o u v := by
  have hc : rc_count Q e o c := by
    obtain ⟨g,hg,xg⟩ := lim
    exact count_add w (count_mul w hd hm dm) hg xg
  have hb := rc_succ (count_mul w hc hc cc) ae
  refine op_batch_induct prod (fun i y => rc_count Q e o i → ∀ q t,
    Within Q e o q c → am_mul Q e o d i q → rpow_at Q e o b i t →
    Within Q e o y t) ?_ ?_ hm x v lim dm pw
  · intro i y io ye _ q t _ _ unit
    have te := rpow_congr w unit (rpow_zero (cd_axis w hb)) am_refl io
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ye (am_rev te))⟩
  intro i j k r l s y z old ih ij dj ok' rr le sy hj q t qc dq pow
  obtain ⟨hi,hy,_⟩ := op_batch_live w hd (rc_null am_refl) old
  obtain ⟨p,_,di⟩ := cd_mul w hd hi
  have pq := op_within_mul w hd ⟨e,count_one w,ij⟩ di dq
  obtain ⟨h,_,power,_⟩ := rpow_total w (cd_axis w hb) hi
  have low := ih hi p h (within_trans w pq qc) di power
  have kr := (rc_add_zero w am_refl).mp (an_swap w ok')
  have rq := am_trans (am_rev kr) (am_congr w dj dq am_refl am_refl)
  have rc : Within Q e o r c :=
    within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rq⟩ qc
  have hr := count_move w (count_mul w hd hj dj) kr
  have la := op_mul_limits w hc hr rc rc rr cc
  have sb := (op_shift w (an_swap w le) (an_swap w ae)).mpr la
  exact op_mul_limits w hb hy sb low sy ((rpow_step w power ij).mp pow)

/-- Taking the final input itself as the ceiling gives the upper
    bound ((dm)²+1)^m, including the empty scan. -/
theorem op_batch_ceiling (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (prod : OPBatch Q e o d o m u) (dm : am_mul Q e o d m x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (pw : rpow_at Q e o b m v) : Within Q e o u v :=
  op_batch_ceiling_at w hd hm prod
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ dm xx ae pw

#print axioms op_batch_ceiling_at
#print axioms op_batch_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
