import BLPassScan
import BLFlip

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

/-- Swap the scans over the two indices of a product dividing n.
    Each traversal is a weighted spacing sum with one divisor pass. -/
theorem bl_pass_flip (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o (BODiv Q e o F) G) :
    BLReturn Q e o (BODiv Q e o G) F := by
  intro n t hn nn scan
  obtain ⟨rows,cols⟩ := bl_pass_cells w data coeff hn
  have left := bk_scan_data (R':=BLPassCell Q e o F G n) w rows cols hn
  have right := bk_scan_data (R':=fun d m v => BLPassCell Q e o F G n m d v) w cols rows hn
  have blank : rc_count Q e o o := rc_null am_refl
  obtain ⟨u,l⟩ := bo_exists w left blank hn
  obtain ⟨v,r⟩ := bo_exists w right blank hn
  have uv := bk_swap (R':=BLPassCell Q e o F G n) w rows cols hn hn l r
  have out := bl_cols w (bo_repeat_data w data) coeff hn nn
  obtain ⟨s,old⟩ := bo_exists w out blank hn
  have us : SameRow Q u s := by
    refine bo_forward w out ?_ l old
    intro m a b hm nm line term
    exact bl_pass_row (H:=BLPassCell Q e o F G n m) w data coeff nn hm nm
      (fun _ _ _ _ h => h) line term
  have vt : SameRow Q v t := by
    refine bo_forward w (bl_cols w (bo_repeat_data w coeff) data hn nn) ?_ r scan
    intro d a b hd nd line term
    exact bl_pass_row (H:=fun m z => BLPassCell Q e o F G n m d z) w coeff data nn hd nd
      (fun _ _ _ _ h => bl_pass_turn w data hd nd h) line term
  exact am_trans (am_rev vt) (am_trans (am_rev uv) (am_trans us (ret n s hn nn old)))

/-- The divisor pass moves to the other reading while the return
    remains the original index. -/
theorem bl_pass (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o (BODiv Q e o F) G) :
    BLReturn Q e o F (BODiv Q e o G) :=
  bl_flip w (bo_repeat_data w coeff) data (bl_pass_flip w data coeff ret)

#print axioms bl_pass_flip
#print axioms bl_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
