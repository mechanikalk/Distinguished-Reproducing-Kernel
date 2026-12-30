import BCrSmall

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

/-- Sum each divisor column first, or read the original first sum at
    every spacing. At spacing one the first sum is unchanged. -/
theorem bcr_first (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (raw : BOScan Q e o G o n u) (pass : BOScan Q e o (BODiv Q e o G) o n v) :
    BOScan Q e o (fun a b => BOScan Q e o (BKStride Q e o G a) o n b) o n v ∧
    (∀ b, BOScan Q e o (BKStride Q e o G e) o n b → SameRow Q u b) := by
  constructor
  · have rows := bk_scan_data (R':=BKStride Q e o G) w
      (fun _ => bk_stride w data) (fun _ => bk_column w data) hn
    have cols := bk_scan_data (R':=fun b a t => BKStride Q e o G a b t) w
      (fun _ => bk_column w data) (fun _ => bk_stride w data) hn
    obtain ⟨s,left⟩ := bo_exists w rows (rc_null am_refl) hn
    obtain ⟨t,right⟩ := bo_exists w cols (rc_null am_refl) hn
    have st := bk_swap (R':=BKStride Q e o G) w
      (fun _ => bk_stride w data) (fun _ => bk_column w data) hn hn left right
    refine ba_fold_move w left (am_trans st (am_rev (bo_prefix w am_refl ?_ pass right am_refl)))
    intro a b x y ha na an' ab input output
    obtain ⟨z,az⟩ := cols.1 a ha na
    exact am_trans (bk_div w data ha na hn an' input az)
      (cols.2.2 a b z y ha na ab az output)
  intro b line
  exact (bo_sum_data w data).2.2 n n u b hn nn am_refl raw
    (bds_stride w data (count_one w) (am_one_live w) hn am_one_left line)

/-- At a spacing strictly above one the first sum stops at the quotient,
    which lies strictly before the original endpoint even when it is zero. -/
theorem bcr_quot (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hi : rc_count Q e o i) (ei : Smaller Q e o e i)
    (l : BOScan Q e o (BKStride Q e o G i) o n u) :
    ∃ q d, rc_count Q e o q ∧ Smaller Q e o q n ∧ am_mul Q e o i q d ∧
      Within Q e o d n ∧ BOScan Q e o G o q u := by
  obtain ⟨j,hj,nj,ej⟩ := ei
  have ni := roc_live w hj (an_swap w ej)
  have src := bk_stride w data hi ni
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,⟨hq,hr,_,d,iq,dr⟩,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w data hi ni hn total
  have dn : Within Q e o d n := ⟨r,hr,dr⟩
  refine ⟨q,d,hq,?_,iq,dn,ba_fold_move w first (bk_same w src stride l)⟩
  rcases hs_row_cases w q o with qo|nq
  · exact ⟨n,hn,nn,an_swap w ((rc_add_zero w qo).mpr am_refl)⟩
  obtain ⟨k,hk,jq⟩ := cd_mul w hj hq
  exact bh_up w ⟨k,hk,fun ko => ((am_zero w jq).mp ko).elim nj nq,
    ad_right w (an_group w) ej am_one_left jq iq⟩ dn

#print axioms bcr_first
#print axioms bcr_quot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
