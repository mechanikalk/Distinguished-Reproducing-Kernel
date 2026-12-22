import OPGridFactDivision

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

/-- Each hit costs at most the available scan when charged p−1 rows.
    For a nonzero quotient j, the shorter scan pays its part within j,
    so the total charge fits within pj. -/
theorem op_grid_fact (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (fac : OPFact Q e o k a) (tv : CountMultiplicity Q e o p a v)
    (hr : rc_count Q e o r) (pred : IntrinsicSum Q r e p)
    (rv : am_mul Q e o r v x) : Within Q e o x k := by
  refine row_count_descent w (fun k => ∀ a v x, OPFact Q e o k a →
    CountMultiplicity Q e o p a v → am_mul Q e o r v x → Within Q e o x k)
    ?_ hk a v x fac tv rv
  intro k hk ih a v x whole full rx
  obtain ⟨j,m,b,n,t,⟨hj,hm,_,s,pj,sm⟩,short,tn,jn,tt⟩ := op_grid_fact_division w hp whole
  have jv := (ag_rows w am_refl am_refl (tally_unique w (hit_weight w p) tt full)).mp jn
  rcases hs_row_cases w j o with jo|nj
  · have no := tally_unit w tn (op_fact_zero w short jo)
    have vo := am_trans (am_rev ((rc_add_zero w no).mp jv)) jo
    have xo := (am_zero w rx).mpr (.inr vo)
    exact ⟨k,hk,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have sk : Within Q e o s k := ⟨m,hm,sm⟩
  have js := cd_drop w hj hp.1 (aq_live w pj hp.2.1 nj) (aq_comm w pj (cd_axis w hj)) hp.2.2.1
  have jk := (op_bound w hk hj).resolve_left (fun kj => read_no_back w js (within_trans w sk kj))
  obtain ⟨u,_,rj⟩ := cd_mul w hr hj
  obtain ⟨y,_,rn⟩ := cd_mul w hr (tally_output w (hit_weight w p) tn)
  have yj := ih j hj jk b n y short tn rn
  have uj := ad_right w (an_group w) pred rj am_one_left pj
  exact within_trans w ((op_shift w (ag_distrib w jv rj rn rx) uj).mpr yj) sk

/-- When p starts at five, its predecessor covers four.
    Thus four copies of pv fit in five copies of the scan. -/
theorem op_grid_fact_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (fac : OPFact Q e o k a) (tv : CountMultiplicity Q e o p a v)
    (low : Within Q e o h p) (pv : am_mul Q e o p v x)
    (lx : am_mul Q e o l x y) (hk' : am_mul Q e o h k z) : Within Q e o y z := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have hh := rc_succ hl five
  have hv := tally_output w (hit_weight w p) tv
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have lr := (op_shift w (an_swap w five) (an_swap w rp)).mp low
  obtain ⟨u,hu,rv⟩ := cd_mul w hr hv
  have uk := op_grid_fact w hp hk fac tv hr rp rv
  obtain ⟨i,_,lu⟩ := cd_mul w hl hu
  obtain ⟨j,_,lv⟩ := cd_mul w hl hv
  obtain ⟨s,_,hs⟩ := cd_mul w hh hu
  have ju := op_within_mul w hv lr (aq_comm w lv (cd_axis w hv)) (aq_comm w rv (cd_axis w hv))
  have uv := ad_right w (an_group w) rp rv am_one_left pv
  have iu := ad_right w (an_group w) five lu am_one_left hs
  exact within_trans w ((op_shift w (ag_distrib w uv lu lv lx) iu).mpr ju)
    (op_within_mul w hh uk hs hk')

#print axioms op_grid_fact
#print axioms op_grid_fact_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
