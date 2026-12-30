import BXdLate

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
variable {E₀ : X → Prop}

/-- A single cutoff before all prime supports, with the count m
    measured on that support. Only the final divisor pass varies. -/
def BXdAll (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n t m x v,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      am_mul Q e o m k x →
      BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v →
      BEBox Q e o x t n v

theorem bxd_all (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) : BXdAll Q e o F := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  have pk := (ri_double w two).mpr kk
  have nj := aq_live w pk (ri_two_live w two) nk
  have old : BEAfter Q e o (BODiv Q e o F) j e := (be_after w).mp thin j hj nj
  obtain ⟨b,hb,delta⟩ := bxd_late w data hj (count_one w) old
  obtain ⟨a,ha,tail⟩ := old
  obtain ⟨c,ab⟩ := plus a b
  refine ⟨c,count_add w ha hb ab,?_⟩
  intro n t m x v hn nn lim ht nt base mk hit
  have hm := (bge_scan w ht nt base).1
  have hx := count_mul w hm hk mk
  obtain ⟨u,orig⟩ := (bo_sum_data w (bo_sum_data w (bo_repeat_data w data))).1 n hn nn
  obtain ⟨z,sub⟩ := (an_group w).reversible.onto v u
  obtain ⟨d,hd,md⟩ := bxd_le w ht nt base
  obtain ⟨l,dt⟩ := plus d t
  obtain ⟨y,tt⟩ := plus t t
  have ml := az_rotate w md dt tt
  obtain ⟨q,hq,mj⟩ := cd_mul w hm hj
  have diff := delta n t m q l u v z hn nn (within_trans w ⟨a,ha,an_swap w ab⟩ lim)
    ht nt base mj (count_add w hd ht dt) (by
      intro a b c d ta mb at' bl
      have at₁ := am_congr w ta (am_one_right w (cd_axis w ht)) am_refl am_refl
      have bm := am_congr w mb (am_one_right w (cd_axis w hm)) am_refl am_refl
      have cy := (an_group w).single ((ag_rows w at₁ am_refl am_refl).mp at') tt
      have dy := (an_group w).single ((ag_rows w bm am_refl am_refl).mp bl) ml
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans cy (am_rev dy))⟩)
    orig hit sub
  have main := be_extend w hm mj (am_one_right w (cd_axis w hm))
    (tail n u hn nn (within_trans w ⟨b,hb,ab⟩ lim) orig)
  have both := be_diff w hq hm (count_add w hd ht dt) main diff sub ml
  have out := bds_data w (bsp_rough_data w (ba_ones w) ht nt) data
  exact be_reduce w (rc_succ (count_one w) two) (ri_two_live w two) hx ht hn
    (bo_signed w (bo_sum_data w out) hit) (packet_commute w mk pk mj)
    ((ri_double w two).mpr tt) both

#print axioms BXdAll
#print axioms bxd_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
