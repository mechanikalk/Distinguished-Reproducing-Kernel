import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k p q u x y z : X}

theorem abc_occurrence_succ (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (ac : IntrinsicSum Q a e c) : Within Q e o c b := by
  obtain ⟨g,hg,ng,ag⟩ := ab
  obtain ⟨t,ht,tg⟩ := (rc_cases hg).resolve_left ng
  exact ⟨t,ht,an_swap w (az_rotate w tg (an_swap w ac) (an_swap w ag))⟩

/-- Starting at the unit, multiplication by a prime advances by
    at least one row at every step. Thus q is strictly below p^q. -/
theorem abc_occurrence_growth (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pq : rpow_at Q e o p q a) : Smaller Q e o q a := by
  refine rpow_induct pq (fun r b => Smaller Q e o r b) ?_ ?_
  · intro r b ro be
    exact ⟨e,count_one w,am_one_live w,(ag_rows w ro am_refl be).mpr
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩
  intro r s b c pb prev rs pc
  have hb := abc_power_count w hp.1 pb
  have nb := abc_power_live w hp.1 hp.2.1 pb
  have bc := cd_drop w hb hp.1 (aq_live w pc hp.2.1 nb)
    (aq_comm w pc (cd_axis w hb)) hp.2.2.1
  have sb := abc_occurrence_succ w prev rs
  exact (abc_order w (count_mul w hp.1 hb pc) (rc_succ (rpow_count pb) rs)).resolve_left
    (fun cs => read_no_back w bc (within_trans w cs sb))

/-- Write i = kq + r with r below k. Then i + 1 ≤ k(q + 1) ≤ k p^q.
    Taking the kth power uses at most the i factors of p available. -/
theorem abc_occurrence_cost (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (hp : CountPrime Q e o p)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (jk : rpow_at Q e o j k x) (kk : rpow_at Q e o k k y)
    (pi' : rpow_at Q e o p i z) (yz : am_mul Q e o y z u) : Within Q e o x u := by
  obtain ⟨q,r,hq,hr,rk,l,kq,lr⟩ := residue_exists w hi hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,rs⟩ := plus r e
  obtain ⟨t,qt⟩ := plus q e
  obtain ⟨b,_,kt⟩ := cd_mul w hk (rc_succ hq qt)
  have lk := ag_distrib w qt kq (am_one_right w (cd_axis w hk)) kt
  have jb := abc_slope_add w (abc_within_self w l) (abc_occurrence_succ w rk rs)
    (az_rotate w lr rs ij) lk
  obtain ⟨a,pq,ha,na,_⟩ := abc_power w hp.1 hp.2.1 hq
  have ta := abc_occurrence_succ w (abc_occurrence_growth w hp pq) qt
  obtain ⟨c,hc,ka⟩ := cd_mul w hk ha
  have bc := abc_mul_mono w hk ha (abc_within_self w k) ta kt ka
  obtain ⟨g,ak,hg,_⟩ := abc_power w ha na hk
  have pl := abc_power_iterate w pq ak (aq_comm w kq (cd_axis w hq))
  have gz := abc_index_power w hp.1 hp.2.1 ⟨r,hr,lr⟩ pl pi'
  have hy := abc_power_count w hk kk
  obtain ⟨v,_,yg⟩ := cd_mul w hy hg
  have xv := abc_power_mono w (rc_succ hi ij) hc (within_trans w jb bc) jk
    ((rpow_product w ka kk ak).mpr yg)
  exact within_trans w xv (abc_mul_mono w hy (abc_power_count w hp.1 pi')
    (abc_within_self w y) gz yg yz)

#print axioms abc_occurrence_succ
#print axioms abc_occurrence_growth
#print axioms abc_occurrence_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
