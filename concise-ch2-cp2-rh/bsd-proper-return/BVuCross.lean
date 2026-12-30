import BDvBack
import BInThin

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

/-- At the crossing of the first row the entire thin summand already
    satisfies its tail bound. The scales and the endpoint agree. -/
theorem bvu_cross (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F H G) (small : BCrSmall Q e o F) (recur : BExRecur Q e o F)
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
    bdv_signed w src small recur hk ha
  obtain ⟨ba,ca,_⟩ := after a (bo_inside w)
  have cn := bh_then w ca an'
  obtain ⟨q,hq,nq,aq⟩ := an'
  have nn := (ro_rise w (roc_nonnegative w ha) ⟨roc_nonnegative w hq,nq⟩ aq).2
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w mid) (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w (bo_sum_data w dst) (rc_null am_refl) hn
  have xv := bpg_total_add w src dst mid add n x y v hn left right read
  obtain ⟨t,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  obtain ⟨d,pt,_⟩ := am_total w (cd_axis w hp) t
  obtain ⟨z,ky,_⟩ := am_total w (am_star_axis w (whole_real w hk)) y
  obtain ⟨l,_,ps⟩ := cd_mul w hp (count_mul w hn hn sq)
  have large := late n y z s hn nn (within_trans w ba ⟨q,hq,aq⟩) right ky sq
  have both := be_plus w box large
    (ag_distrib w xv kx ky (am_compose w pj jv pt)) ((ri_double w two).mp ps)
  have fit := be_drop w hp (ri_two_live w two) (count_mul w hn hn sq)
    (whole_mul w hj (bo_signed w (bo_sum_data w mid) read) jv) pt ps both
  obtain ⟨r,ts⟩ := plus t s
  obtain ⟨g,tg⟩ := grp.reversible.onto t o
  exact ⟨n,v,t,s,r,hn,nn,cn,read,jv,sq,ts,
    bds_harmonic_add w (bo_inside w) (bk_upper w (be_neg w tg fit)) tg ts⟩

/-- Add the two first sums on a common tail. -/
theorem bvu_small (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F H G) (left : BCrSmall Q e o F)
    (right : BCrSmall Q e o H) : BCrSmall Q e o G := by
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  obtain ⟨a,ha,early⟩ := left k hk nk
  obtain ⟨b,hb,late⟩ := right k hk nk
  obtain ⟨c,hc,after⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n v y s hn nn cn read mv sq
  obtain ⟨an',bn,_⟩ := after n cn
  obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨z,last⟩ := bo_exists w dst (rc_null am_refl) hn
  obtain ⟨u,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨r,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨t,kz,_⟩ := am_total w (cd_axis w hk) z
  have xv := bpg_scan_add w src dst mid add n x z v hn first last read
  exact bb_middle_half w two hm pm (bo_signed w mid read) (count_mul w hn hn sq) mv kv
    (fun _ ss => be_plus w (early n x u s hn nn an' first kx sq)
      (late n z t s hn nn bn last kz sq) (ag_distrib w xv kx kz kv) ss)

#print axioms bvu_cross
#print axioms bvu_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
