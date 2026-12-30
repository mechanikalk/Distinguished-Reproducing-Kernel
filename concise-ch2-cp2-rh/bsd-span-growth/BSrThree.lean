import BSrMatch
import BSrPeriod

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

/-- Three divides the actual mask. This includes the singular case. -/
theorem bsr_three (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e m) (mt : IntrinsicSum Q m e t) : CountDvd Q e o t h := by
  obtain ⟨n,q,j,k,c,b,g,y,u,l,r,ee,en,nn,⟨i,qq,qi⟩,cube,bb,jc,kb,gy,uu,ql,nr⟩ := mask
  have hn := rc_succ (count_one w) ee
  have hq := count_add w (count_one w) hn en
  have hj := count_mul w hn hn nn
  have hk := count_mul w hq (count_mul w hq hq qq) qi
  have hg := whole_mul w (.inl hj) (bp_whole_cube w hA cube) jc
  have hy := count_mul w hk (whole_square w hB bb) kb
  have hl := whole_square w (whole_add w hg (.inl hy) gy) uu
  have qt := (an_group w).single
    ((ag_rows w ((an_group w).single ee two) am_refl am_refl).mp (an_swap w en)) mt
  exact cd_trans w (show CountDvd Q e o t r from ⟨l,hl,am_move w ql qt am_refl am_refl⟩)
    ⟨n,hn,aq_comm w nr (cd_axis w (count_mul w hq hl ql))⟩

/-- At the first period permitting two comparable representatives,
    the scan gives two. The supported initial rate is exactly one. -/
theorem bsr_unit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e m) (mt : IntrinsicSum Q m e t) :
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
    BGeRead Q e o (BFsInside Q e o t) (BUCoeff Q e o A B h) e e := by
  have he := count_one w
  have ne := am_one_live w
  have hm := rc_succ he two
  have hp := count_prime_three w two mt
  have te := am_one_right w (cd_axis w hp.1)
  have miss : ¬ CountDvd Q e o t e := by
    rintro ⟨d,hd,td⟩
    exact hp.2.2.1 (factor_one w hp.1 hd td).1
  constructor
  · obtain ⟨x,old⟩ := bo_exists w (bsp_rough_data w (ba_ones w) he ne) (rc_null am_refl) he
    obtain ⟨y,read,_⟩ := bsr_period w hm (roc_live w he two) mt
    have xe := bge_scan_one w he ne old am_refl
    have my := (bop_density w hp he ne te old read).2 miss m mt
    exact ba_fold_move w read (am_congr w my (am_one_right w (cd_axis w hm)) am_refl xe)
  have data := (bu_reading w hA hB mask).1
  have unit := bge_unit w data (bu_start am_refl am_refl) he am_refl
  exact bge_omit w hA hB mask (bo_begin am_refl) hp (bfs_inside w hp.1)
    (bo_begin am_refl) (bsr_three w hA hB mask two mt)
    (bge_agree w (bfs_keep w data (bfs_inside w he)) (bfs_step w data hp he te miss) unit)

/-- The fixed comparison at three. Both powers and the initial
    reading are determined before testing either conclusion. -/
theorem bsr_fixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e m) (prime : CountPrime Q e o m) (mt : IntrinsicSum Q m e t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) l G) (lj : IntrinsicSum Q l e j) :
    ((∃ i C p q c, BSrMeasure Q e o A B t m e e i C p q c ∧
      BGeRead Q e o (BFsInside Q e o t) G p q) ↔ BUIndependent Q e o A B j) ∧
    ∃ v u c, rpow_at Q e o t l v ∧ rpow_at Q e o m l u ∧ IntrinsicSum Q v c o ∧
      BGeRead Q e o (BFsInside Q e o t) G v u ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c u) := by
  obtain ⟨scan,rate⟩ := bsr_unit w hA hB mask two mt
  have he := count_one w
  have ne := am_one_live w
  have hp := count_prime_three w two mt
  have lt : Smaller Q e o m t := ⟨e,he,ne,mt⟩
  have src := (bu_reading w hA hB mask).1
  have hl := (bo_layer w src path).1
  obtain ⟨v,tv,hv⟩ := bmo_pow w hp.1 hl
  obtain ⟨u,mu,hu⟩ := bmo_pow w prime.1 hl
  obtain ⟨c,vc⟩ := (an_group w).reversible.onto v o
  have here := bsr_rate w hA hB mask path hp.1 hp.2.1 scan he he rate tv mu
    (am_one_right w (cd_axis w hv)) (am_one_right w (cd_axis w hu))
  exact ⟨(bsr_match w hA hB mask nh prime.1 prime.2.1 prime.2.2.1 mt scan lt he ne he ne rate path lj).1,
    v,u,c,tv,mu,vc,here,bge_layer w src path lj (bfs_inside w hp.1) hv hu (bmo_live w prime.2.1 mu) here vc⟩

#print axioms bsr_three
#print axioms bsr_unit
#print axioms bsr_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
