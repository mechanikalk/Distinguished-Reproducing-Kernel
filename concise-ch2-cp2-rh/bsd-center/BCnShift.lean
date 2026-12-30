import BCnShiftPast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n t r x y v : X}

/-- A shift by a full spacing adds the same unspaced triangle at every
    spacing. Its next summand is the increment supplied by bsp_shift. -/
theorem bcn_l_shift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (ad : IntrinsicSum Q a d n) (ae : IntrinsicSum Q a e t)
    (old : BCnL Q e o a d x) (tri : BCnT Q e o t r) (new : BCnL Q e o n d y) :
    IntrinsicSum Q x r y := by
  have data := bcn_shift_data w hd nd
  have first := bo_sum_data w (ba_ones w)
  have triangle := bo_sum_data w first
  refine rc_induct ha (fun a => ∀ n t x r y, IntrinsicSum Q a d n → IntrinsicSum Q a e t →
    BCnL Q e o a d x → BCnT Q e o t r → BCnL Q e o n d y → IntrinsicSum Q x r y)
    ?_ ?_ n t x r y ad ae old tri new
  · intro a ao n t x r y ad ae old tri new
    have dn := (rc_add_zero w ao).mp (an_swap w ad)
    have et := (rc_add_zero w ao).mp (an_swap w ae)
    have hit := cd_zero w (count_one w) (show SameRow Q o o from am_refl)
    have unit : BCnT Q e o e e := bo_initial w hit (bo_initial w hit am_refl)
    have er := triangle.2.2 e t e r (count_one w) (am_one_live w) et unit tri
    exact an_swap w ((rc_add_zero w (bk_empty w ao old)).mpr
      (am_trans (am_rev er) (am_rev (bcn_l_first w hd nd dn new))))
  intro i j hi ih ij n t x r y jd jt old tri new
  have hj := rc_succ hi ij
  obtain ⟨m,im⟩ := (an_group w).reversible.toProbeSum.total i d
  have hm := count_add w hi hd im
  have mn := bp_swap w ij jd im
  obtain ⟨u,atI⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨v,atM⟩ := bo_exists w data (rc_null am_refl) hm
  obtain ⟨s,atJ⟩ := triangle.1 j hj (roc_live w hi ij)
  obtain ⟨k,termJ⟩ := data.1 j hj (roc_live w hi ij)
  obtain ⟨l,termN⟩ := data.1 n (rc_succ hm mn) (roc_live w hm mn)
  obtain ⟨q,termT⟩ := first.1 t (rc_succ hj jt) (roc_live w hj jt)
  have sr := (ag_rows w am_refl (ba_triangle_scan w termT) am_refl).mp
    (bk_next w first hj jt atJ termT tri)
  exact bp_grid w (ih m j u s v im ij atI atJ atM)
    (bsp_shift w hd nd hj jd jt termJ termN) (bk_next w data hm mn atM termN new)
    (bk_next w data hi ij atI termJ old) sr

/-- Shift by the middle spacing. The three full shifts share one
    triangle, leaving the final term at d and the missing term at c. -/
theorem bcn_shift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (ha : rc_count Q e o a) (ab : IntrinsicSum Q a b n)
    (old : BCnJ Q e o d b c a x) (new : BCnJ Q e o d b c n y)
    (step : BCnV Q e o d c n v) : IntrinsicSum Q x v y := by
  obtain ⟨A,B,C,g,h,dA,bB,cC,Bg,Ch,hx⟩ := old
  obtain ⟨U,V,W,i,j,dU,bV,cW,Vi,Wj,jy⟩ := new
  obtain ⟨s,l,q,ns,dl,cq,qv⟩ := step
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hb := rc_succ hd db
  have nb := roc_live w hd db
  have hc := rc_succ hb bc
  have nc := roc_live w hb bc
  have hn := count_add w ha hb ab
  obtain ⟨m,ad⟩ := plus a d
  have hm := count_add w ha hd ad
  have mn := defect_assoc w ad db ab
  have ac := az_rotate w ab bc ns
  obtain ⟨t,ae⟩ := plus a e
  obtain ⟨r,tri⟩ := (bo_sum_data w (bo_sum_data w (ba_ones w))).1 t
    (rc_succ ha ae) (roc_live w ha ae)
  have left := bcn_shift_data w hd nd
  have right := bcn_shift_data w hc nc
  obtain ⟨I,dI⟩ := bo_exists w left (rc_null am_refl) hm
  obtain ⟨J,cJ⟩ := bo_exists w right (rc_null am_refl) (rc_succ hn ns)
  have AI := bcn_l_shift w hd nd ha ad ae dA tri dI
  have BV := bcn_l_shift w hb nb ha ab ae bB tri bV
  have CJ := bcn_l_shift w hc nc ha ac ae cC tri cJ
  have Il := bk_next w left hm mn dI dl dU
  have Wq := bk_next w right hn ns cW cq cJ
  have Vg := bp_swap w Bg AI BV
  have Jh := bp_swap w Ch BV CJ
  obtain ⟨R,gl⟩ := plus g l
  obtain ⟨S,qh⟩ := plus q h
  have Ri := grp.cancel (az_rotate w Vg gl Il) Vi am_refl
  have Sj := grp.cancel (az_rotate w Wq qh Jh) Wj am_refl
  obtain ⟨z,xv⟩ := plus x v
  have jz := (ag_rows w Sj am_refl Ri).mp (bp_grid w hx qv gl (an_swap w qh) xv)
  exact (ag_rows w am_refl am_refl (grp.cancel jz jy am_refl)).mp xv

#print axioms bcn_l_shift
#print axioms bcn_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
