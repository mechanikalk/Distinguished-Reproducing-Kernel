import BKFold
import BKDiv

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

theorem bk_at_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) : BOData Q e o (BKAt Q e o F n) :=
  bk_scan_data (R':=fun m => BOScan Q e o (BKStride Q e o F m) o) w
    (fun _ hm nm => bo_sum_data w (bk_stride w data hm nm))
    (fun _ hi _ => bk_scan_data (R':=BKStride Q e o F) w
      (fun _ => bk_stride w data) (fun _ => bk_column w data) hi) hn

/-- The total at the next depth is exactly the sum at the same
    endpoint of the totals of the old reading at every spacing. -/
theorem bk_transfer (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (total : BOTotal Q e o (BODiv Q e o F) n u)
    (sum : BOScan Q e o (BKAt Q e o F n) o n v) : SameRow Q u v := by
  have transposed := bk_scan_data (R':=fun b a t => BKStride Q e o F a b t) w
    (fun _ => bk_column w data) (fun _ => bk_stride w data) hn
  obtain ⟨z,mid⟩ := bo_exists w (bo_sum_data w transposed) (rc_null am_refl) hn
  have uz := bk_total_prefix w transposed
    (fun _ _ _ hi ni => bk_div w data hi ni hn) total mid
  exact am_trans uz (am_rev (bk_fold (R':=BKStride Q e o F) w (fun _ => bk_stride w data)
    (fun _ => bk_column w data) hn hn sum mid))

#print axioms bk_at_data
#print axioms bk_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
