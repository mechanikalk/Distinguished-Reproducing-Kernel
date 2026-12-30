import OPShiftCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- One common multiple c through mk. Squaring c before applying
    the old cubic estimate pays for the two separate distances. -/
theorem op_shift_cover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ k, rc_count Q e o k → Within Q e o Z k →
      ∃ i B A n c Y V, (¬ SameRow Q k o) ∧ am_mul Q e o d k i ∧ OPFact Q e o i B ∧
        OPSilent Q e o A ∧ CountDvd Q e o A B ∧ am_mul Q e o m k n ∧
        rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t Y ∧
        am_mul Q e o Y Y V ∧ Smaller Q e o V A ∧
        ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨G,mm⟩ := plus m m
  obtain ⟨R,hR,lg⟩ := cd_mul w hl (count_add w hm hm mm)
  obtain ⟨s,hs,tr⟩ := cd_mul w ht hR
  obtain ⟨b,hb,ts⟩ := cd_mul w ht hs
  obtain ⟨h,bh⟩ := plus b e
  obtain ⟨Z,hZ,nZ,all⟩ := op_grid_uniform w two three four (rc_succ hb bh)
  refine ⟨Z,hZ,nZ,?_⟩
  intro k hk low
  have nk : ¬ SameRow Q k o := by
    intro ko
    obtain ⟨i,hi,zi⟩ := low
    exact nZ (ro_proper w (roc_nonnegative w hZ) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ko).mp zi)).1
  obtain ⟨i,hi,dk⟩ := cd_mul w hd hk
  obtain ⟨B,fact⟩ := op_fact_exists w hi
  obtain ⟨A,u,v,p,ha,ab,hu,cube,du,pv⟩ := all k i B hk low dk fact
  obtain ⟨n,hn,mk⟩ := cd_mul w hm hk
  obtain ⟨j,hj,ln⟩ := cd_mul w hl hn
  obtain ⟨x,_,dj,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨c,hc,nc,cx,cover⟩ := op_short_cover w two three four hn (aq_live w mk nm nk) ln dj
  obtain ⟨Y,_,ct,_⟩ := rpow_total w (cd_axis w hc) ht
  have hY := op_period_power_count w hc ct
  obtain ⟨V,_,yy⟩ := cd_mul w hY hY
  obtain ⟨P',hP,cc⟩ := cd_mul w hc hc
  obtain ⟨N,nn⟩ := plus n n
  obtain ⟨J,jj⟩ := plus j j
  obtain ⟨X',_,xx⟩ := cd_mul w (op_period_power_count w hd dj) (op_period_power_count w hd dj)
  obtain ⟨N',_,gk⟩ := cd_mul w (count_add w hm hm mm) hk
  obtain ⟨J',_,lN⟩ := cd_mul w hl (count_add w hn hn nn)
  have gN := am_move w gk am_refl am_refl ((an_group w).single (ad_right w (an_group w) mm mk mk gk) nn)
  have lJ := am_move w lN am_refl am_refl ((an_group w).single (ag_distrib w nn ln ln lN) jj)
  have cost := op_cover_cost w two three hk nk lg tr ts bh gN hu lJ (rpow_add w dj dj jj xx)
    hP (op_mul_limits w (op_period_power_count w hd dj) hc cx cx cc xx)
    ((rpow_product w cc ct ct).mpr yy) ha.1 cube du pv
  exact ⟨i,B,A,n,c,Y,V,nk,dk,fact,ha,ab,mk,hc,nc,ct,yy,cost,cover⟩

#print axioms op_shift_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
