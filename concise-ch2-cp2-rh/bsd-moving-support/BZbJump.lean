import BZbNonunit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {F G : X → X → Prop} {A B h : X}

/-- Separate both ends of the same spacing scan, retaining the signed
    total, the middle sum and the last weight at the given endpoint. -/
theorem bzb_jump_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (ha : rc_count Q e o a) (an' : IntrinsicSum Q a e n)
    (index : BOTotal Q e o (BLIndex Q) n z) :
    ∃ x s u c, BOTotal Q e o F n x ∧
      BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) n) o a s ∧
      IntrinsicSum Q x s u ∧ BLWeight Q e o F n c ∧ IntrinsicSum Q u c z := by
  have weights := bl_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨s,rest⟩ := bo_exists w (bl_rest_data w data weights hn) (rc_null am_refl) ha
  obtain ⟨c,last⟩ := weights.1 n hn nn
  obtain ⟨u,xs⟩ := plus x s
  obtain ⟨t,sc⟩ := plus s c
  have xt := bl_cut w data one weights (bl_reproduce w data one)
    hn nn ne ha an' last total rest index sc
  exact ⟨x,s,u,c,total,rest,xs,last,defect_assoc w xs sc xt⟩

/-- The increment between adjacent depths at every nonunit is the
    proper divisor sum of the new weights. Both readings use the same
    endpoint and the same index total, also at composite endpoints. -/
theorem bzb_jump (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e) :
    ∃ a x s u y t v c d q, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧
      BOTotal Q e o G n x ∧
      BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s ∧
      IntrinsicSum Q x s u ∧ BOTotal Q e o (BODiv Q e o G) n y ∧
      BOScan Q e o (BLRest Q e o (BODiv Q e o G) (BLWeight Q e o (BODiv Q e o G)) n) o a t ∧
      IntrinsicSum Q y t v ∧ BLWeight Q e o G n c ∧ BLWeight Q e o (BODiv Q e o G) n d ∧
      BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q ∧
      IntrinsicSum Q d q c ∧ IntrinsicSum Q u q v := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨a,ha,an'⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨z,index⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 n hn nn
  obtain ⟨x,s,u,c,total,rest,xs,nc,uc⟩ := bzb_jump_read w data one hn nn ne ha an' index
  have next := bo_repeat_data w data
  obtain ⟨y,t,v,d,total',rest',yt,nd,vd⟩ := bzb_jump_read w next
    (bo_initial w (cd_self w (count_one w)) one) hn nn ne ha an' index
  have weights := bl_data w next
  obtain ⟨q,proper⟩ := (bin_data w weights).1 n hn nn
  obtain ⟨l,all⟩ := (bo_repeat_data w weights).1 n hn nn
  have lc := bl_shift w data one n l c hn nn all nc
  have dq := (ag_rows w am_refl am_refl lc).mp (bin_add w weights hn nn nd proper all)
  obtain ⟨m,uq⟩ := (an_group w).reversible.toProbeSum.total u q
  have md := defect_assoc w uq (an_swap w dq) uc
  have mv := (an_group w).cancel (an_swap w md) (an_swap w vd) am_refl
  exact ⟨a,x,s,u,y,t,v,c,d,q,ha,an',total,rest,xs,total',rest',yt,nc,nd,proper,dq,
    (ag_rows w am_refl am_refl mv).mp uq⟩

#print axioms bzb_jump_read
#print axioms bzb_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
