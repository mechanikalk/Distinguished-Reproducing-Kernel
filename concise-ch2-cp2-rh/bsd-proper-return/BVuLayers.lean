import BVuSubtract
import BDvFlat
import BInStack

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Apply exactly the same full passes to both sides of the
    proper-divisor split. There is no choice of a residual sequence. -/
theorem bvu_full (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BORepeat Q e o (BInPass Q e o F) j G) :
    ∃ H, BORepeat Q e o F j H ∧ BGeAdd Q e o H G (BODiv Q e o H) := by
  refine (path (fun i R => BOData Q e o R ∧
    ∃ H, BORepeat Q e o F i H ∧ BGeAdd Q e o H R (BODiv Q e o H)) ?_ ?_).2
  · exact fun _ io => ⟨bin_data w src,_,bo_begin io,fun _ _ _ _ => bin_add w src⟩
  rintro _ _ _ ⟨data,H,old,add⟩ ij
  have out := (bo_layer w src old).2
  exact ⟨bo_repeat_data w data,_,bo_more old ij,bpg_div_add w out data (bo_repeat_data w out) add⟩

/-- The whole triangle of i proper and j full passes follows from a
    single success at k. Both predecessors of each difference still
    have combined depth at most k. -/
theorem bvu_layers (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BInStack Q e o (BUCoeff Q e o A B h) i G)
    (walk : BORepeat Q e o G j H) (ij : IntrinsicSum Q i j l) (lk : Within Q e o l k)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) k) : BVuBack Q e o H ∧ BWnFlat Q e o H := by
  refine (path (fun a R => BOData Q e o R ∧ ∀ b U d, BORepeat Q e o R b U →
    IntrinsicSum Q a b d → Within Q e o d k → BVuBack Q e o U ∧ BWnFlat Q e o U) ?_ ?_).2
    j H l walk ij lk
  · intro a ao
    have src := (bu_reading w hA hB mask).1
    refine ⟨src,?_⟩
    rintro b U d old ab ⟨t,ht,dt⟩
    have bd := (rc_add_zero w ao).mp (an_swap w ab)
    have bt := (ag_rows w (am_rev bd) am_refl am_refl).mp dt
    exact ⟨bvu_fade w (bo_layer w src old).2 ((bsp_split w src old ht bt).mp fade),
      bdv_local w hA hB mask nh old fade⟩
  rintro a b R ⟨src,ih⟩ ab
  have data := bin_data w src
  refine ⟨data,?_⟩
  intro m U d old bm dk
  obtain ⟨V,prior,add⟩ := bvu_full w src old
  have out := (bo_layer w src prior).2
  have aux := (bo_layer w data old).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,mp⟩ := plus m e
  obtain ⟨q,aq⟩ := plus a m
  have ap := az_rotate w ab (an_swap w mp) bm
  have qd := (rc_add_step w mp aq).mp ap
  have lower := ih m V q prior aq (within_trans w ⟨e,count_one w,qd⟩ dk)
  have upper := ih p _ d (bo_more prior mp) ap dk
  exact ⟨bvu_sub w (bo_repeat_data w out) out aux
    (fun n x y z hn nn nx ny nz => an_swap w (add n y x z hn nn ny nx nz)) upper.1 lower.1,
    bdv_flat w out aux (bo_repeat_data w out) add lower.2 upper.2⟩

#print axioms bvu_full
#print axioms bvu_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
