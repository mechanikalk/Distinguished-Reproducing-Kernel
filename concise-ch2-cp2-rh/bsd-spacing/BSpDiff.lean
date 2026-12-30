import BBReturn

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
variable {F G H : X → X → Prop}

/-- Removing one copy at spacing p leaves the difference G. -/
def BSpDiff (Q : X → X → Prop) (e o p : X) (F G : X → X → Prop) : Prop :=
  ∀ n x y t, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → BKStride Q e o F p n y → G n t → IntrinsicSum Q t y x

/-- The same divisor test preserves a sum of two entries. Use the
    comparison of four scans with the extra multiplier set to zero. -/
theorem bsp_diff_scan (w : rw_marked Q e o f M D P)
    (aux : BOData Q e o H) (out : BOData Q e o G)
    (rel : ∀ n x y t, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → H n y → G n t → IntrinsicSum Q t y x)
    (left : BOScan Q e o F d n x) (mid : BOScan Q e o H d n y)
    (right : BOScan Q e o G d n t) : IntrinsicSum Q t y x := by
  obtain ⟨i,_,u,hi,_,gu,b,c,r,ob,ei,xb,uc⟩ :=
    be_scan (F:=F) w aux aux out (am_null w) am_unit
      (fun m a l _ v hm nm fa hl _ gv => ⟨o,l,a,am_zero_left,am_one_left,
        (rc_add_zero w am_refl).mpr am_refl,rel m a l v hm nm fa hl gv⟩) left
  have iy := bo_forward w aux
    (fun m _ _ hm nm => aux.2.2 m m _ _ hm nm am_refl) hi mid
  have ut := bo_forward w out
    (fun m _ _ hm nm => out.2.2 m m _ _ hm nm am_refl) gu right
  have ci := am_congr w ei am_one_left am_refl am_refl
  have xr := (rc_add_zero w ((am_zero w ob).mpr (.inl am_refl))).mp xb
  exact (ag_rows w ut (am_trans ci iy) (am_rev xr)).mp uc

/-- Divisor sums commute with removing one spaced copy. -/
theorem bsp_diff_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) :
    BSpDiff Q e o p (BODiv Q e o F) (BODiv Q e o G) := by
  intro n x y t hn nn left first right
  have aux := bk_stride w data hp.1 hp.2.1
  obtain ⟨i,mid⟩ := (bo_repeat_data w aux).1 n hn nn
  have iy := be_scan_stride w data hp.1 hp.2.1 n i y hn nn mid first
  exact (ag_rows w am_refl iy am_refl).mp (bsp_diff_scan w aux out rel left mid right)

theorem bsp_diff_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (left : BOTotal Q e o F n x)
    (first : BKAt Q e o F n p y) (right : BOTotal Q e o G n t) : IntrinsicSum Q t y x := by
  have aux := bk_stride w data hp.1 hp.2.1
  exact bsp_diff_scan (F:=BOScan Q e o F o) w (bo_sum_data w aux) (bo_sum_data w out)
    (fun _ _ _ _ _ _ => bsp_diff_scan (F:=F) w aux out rel) left first right

/-- At twice the requested magnification each input fits one square.
    Their difference therefore fits the original test. -/
theorem bsp_diff_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (thin : BOThin Q e o F) : BOThin Q e o G := by
  have aux := bk_stride w data hp.1 hp.2.1
  have stride := be_forward_stride w data hp.1 hp.2.1 thin
  intro k hk nk
  obtain ⟨a,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,ak⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have nj := aq_live w ak (ri_two_live w two) nk
  obtain ⟨b,hb,early⟩ := thin j hj nj
  obtain ⟨d,hd,late⟩ := stride j hj nj
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  refine ⟨l,hl,?_⟩
  intro n t u r hn nn ln right kt sq
  obtain ⟨bn,dn,_⟩ := after n ln
  obtain ⟨x,left⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,first⟩ := (bo_sum_data w (bo_sum_data w aux)).1 n hn nn
  have ty := bsp_diff_total w data out hp rel left first right
  obtain ⟨s,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨i,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨v,jt,_⟩ := am_total w (cd_axis w hj) t
  exact bb_middle_half w two hk ak (bo_signed w (bo_sum_data w out) right)
    (count_mul w hn hn sq) kt jt (fun _ rr =>
      bq_box_diff w (early n x s r hn nn bn left jx sq) (late n y i r hn nn dn first jy sq)
        (ag_distrib w ty jt jy jx) rr)

/-- At every depth the two readings still differ by one spaced copy. -/
theorem bsp_diff_fades (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (fade : BOFades Q e o F j) : BOFades Q e o G j := by
  obtain ⟨U,path,thin⟩ := fade
  have pair : BOData Q e o U ∧ ∃ V, BORepeat Q e o G j V ∧ BSpDiff Q e o p U V := by
    refine path (fun i R => BOData Q e o R ∧ ∃ S,
      BORepeat Q e o G i S ∧ BSpDiff Q e o p R S) (fun _ io => ⟨data,G,bo_begin io,rel⟩) ?_
    rintro _ _ R ⟨src,S,prev,old⟩ step
    exact ⟨bo_repeat_data w src,_,bo_more prev step,
      bsp_diff_pass w src (bo_layer w out prev).2 hp old⟩
  obtain ⟨src,V,back,diff⟩ := pair
  exact ⟨V,back,bsp_diff_forward w src (bo_layer w out back).2 hp diff thin⟩

#print axioms BSpDiff
#print axioms bsp_diff_scan
#print axioms bsp_diff_pass
#print axioms bsp_diff_total
#print axioms bsp_diff_forward
#print axioms bsp_diff_fades
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
