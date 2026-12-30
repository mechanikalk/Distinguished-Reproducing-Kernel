import BDvBack
import BWnShift
import BWnThin
import BWnTransfer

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

/-- Subtract changes measured with the same start and offset.
    The row difference is taken before both running sums. -/
theorem bdv_flat (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F G H) (left : BWnFlat Q e o F)
    (right : BWnFlat Q e o H) : BWnFlat Q e o G := by
  intro m C hm nm hC nC
  have grp := an_group w
  obtain ⟨p,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  obtain ⟨a,ha,early⟩ := left k C hk nk hC nC
  obtain ⟨b,hb,late⟩ := right k C hk nk hC nC
  obtain ⟨c,hc,after⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n r l j t x y d u z hn nn cn root Cr hj jl nj nx ty xd mu sq
  obtain ⟨an',bn,_⟩ := after n cn
  have ht := count_add w hn hj nj
  obtain ⟨a₁,first⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨b₁,last⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) ht
  obtain ⟨c₁,start⟩ := bo_exists w (bo_sum_data w dst) (rc_null am_refl) hn
  obtain ⟨d₁,stop⟩ := bo_exists w (bo_sum_data w dst) (rc_null am_refl) ht
  obtain ⟨v,av⟩ := grp.reversible.onto a₁ b₁
  obtain ⟨s,vd⟩ := grp.reversible.toProbeSum.total v d
  have sums := bpg_total_add w src mid dst add
  have cs := bp_grid w av xd (sums t b₁ y d₁ ht last ty stop)
    (sums n a₁ x c₁ hn first nx start) vd
  obtain ⟨V',kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨D',kd,_⟩ := am_total w (cd_axis w hk) d
  obtain ⟨S',ks,_⟩ := am_total w (cd_axis w hk) s
  have one := early n r l j t a₁ b₁ v V' z hn nn an' root Cr hj jl nj first last av kv sq
  have both := late n r l j t c₁ d₁ s S' z hn nn bn root Cr hj jl nj start stop cs ks sq
  have rows := bo_sum_data w mid
  have hd := bpo_diff w (bo_signed w rows ty) (bo_signed w rows nx) (an_swap w xd)
  exact bb_middle_half w two hm pm hd (count_mul w hn hn sq) mu kd
    (fun _ zz => bq_box_diff w both one (an_swap w (ag_distrib w vd kv kd ks)) zz)

/-- Local flatness of each full row follows from one fade of the same
    coefficient. This step alone says nothing about the levels. -/
theorem bdv_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) k) : BWnFlat Q e o G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  obtain ⟨H,other,thin⟩ := fade
  have out := (bo_layer w src other).2
  have chord := bwn_chord w out (bwn_shift w hA hB mask nh other)
  have slope := bwn_slope w out chord (bwn_thin w out thin)
  exact bwn_flat w data (bwn_chord w data (bwn_shift w hA hB mask nh path))
    ((bwn_same w src path).mp ((bwn_same w src other).mpr slope))

#print axioms bdv_flat
#print axioms bdv_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
