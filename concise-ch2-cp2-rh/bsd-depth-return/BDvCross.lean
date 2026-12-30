import BCrRun
import BGeRows
import BPgAdd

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

/-- Cross with a signed magnification. In particular, both signs use
    one endpoint, which can be required to lie past a given cutoff. -/
theorem bdv_signed (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (small : BCrSmall Q e o F) (recur : BExRecur Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c) :
    ∃ n x y s, rc_count Q e o n ∧ Smaller Q e o c n ∧ BOTotal Q e o F n x ∧
      am_mul Q e o j x y ∧ am_mul Q e o n n s ∧ Box Q e o y s := by
  have grp := an_group w
  rcases hs_row_cases w j o with jo|nj
  · obtain ⟨n,cn⟩ := grp.reversible.toProbeSum.total c e
    have hn := rc_succ hc cn
    obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
    exact ⟨n,x,o,s,hn,⟨e,count_one w,am_one_live w,cn⟩,total,
      am_move w am_zero_left (am_rev jo) am_refl am_refl,sq,
      o,rc_null am_refl,⟨s,hs,(grp.reversible.toProbeSum.zero (ra_origin w) s).1⟩,.inl am_refl⟩
  have axis := am_star_axis w (whole_real w hj)
  rcases hj with pos|⟨m,hm,mj⟩
  · exact bcr_cross w data small recur j c pos nj hc
  have nm := fun mo => nj ((rc_add_zero w mo).mp (an_swap w mj))
  obtain ⟨n,x,u,s,hn,cn,total,mx,sq,box⟩ := bcr_cross w data small recur m c hm nm hc
  obtain ⟨y,jx,_⟩ := am_total w axis x
  exact ⟨n,x,y,s,hn,cn,total,jx,sq,be_neg w (ad_right w grp mj mx jx am_zero_left) box⟩

/-- At the last common pass H is small on a tail. F can still need
    further passes. Cross F inside that tail, then subtract at the
    same endpoint. Neither summand is replaced by a free remainder. -/
theorem bdv_cross (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F G H) (later : BOFades Q e o F i)
    (thin : BOThin Q e o H) : BExRecur Q e o G := by
  intro j c hj hc
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨k,pj,_⟩ := am_total w (cd_axis w hp) j
  have hk := whole_mul w (.inl hp) hj pj
  obtain ⟨b,hb,late⟩ := bex_signed w hk thin
  obtain ⟨a,ha,after⟩ := bb_middle_after w hb hc
  obtain ⟨n,x,u,s,hn,an',left,kx,sq,box⟩ :=
    bdv_signed w src (bcr_descend w src later) (bex_descend w src later) hk ha
  obtain ⟨ba,ca,_⟩ := after a (bo_inside w)
  have cn := bh_then w ca an'
  obtain ⟨q,hq,nq,aq⟩ := an'
  have nn := (ro_rise w (roc_nonnegative w ha) ⟨roc_nonnegative w hq,nq⟩ aq).2
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w mid) (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w (bo_sum_data w dst) (rc_null am_refl) hn
  have xv := bpg_total_add w src mid dst add n x v y hn left read right
  obtain ⟨t,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  obtain ⟨d,pt,_⟩ := am_total w (cd_axis w hp) t
  obtain ⟨z,ky,_⟩ := am_total w (am_star_axis w (whole_real w hk)) y
  obtain ⟨l,_,ps⟩ := cd_mul w hp (count_mul w hn hn sq)
  have large := late n y z s hn nn (within_trans w ba ⟨q,hq,aq⟩) right ky sq
  have both := bq_box_diff w large box
    (an_swap w (ag_distrib w xv kx (am_compose w pj jv pt) ky)) ((ri_double w two).mp ps)
  have fit := be_drop w hp (ri_two_live w two) (count_mul w hn hn sq)
    (whole_mul w hj (bo_signed w (bo_sum_data w mid) read) jv) pt ps both
  obtain ⟨r,ts⟩ := plus t s
  obtain ⟨g,tg⟩ := grp.reversible.onto t o
  exact ⟨n,v,t,s,r,hn,nn,cn,read,jv,sq,ts,
    bds_harmonic_add w (bo_inside w) (bk_upper w (be_neg w tg fit)) tg ts⟩

#print axioms bdv_signed
#print axioms bdv_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
