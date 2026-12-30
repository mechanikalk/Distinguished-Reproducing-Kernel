import BYjCut
import BYjBound
import BSmGrowth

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Leave only spacings all of whose prime factors are at most r.
    One admissible r per endpoint suffices. -/
def BYjInside (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ r a, BYjCut Q e o k m n r ∧
        BOScan Q e o (BFsKeep Q o
          (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
          (BKAt Q e o G n)) o n a ∧ BEBox Q e o m e n a

theorem byj_inside (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k)
    (linear : BGrLinear Q e o k (BODiv Q e o G)) :
    BOThin Q e o (BODiv Q e o G) ↔ BYjInside Q e o k G := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro thin m hm nm
    obtain ⟨d,hd,all⟩ := bsm_growth w data thin m hm nm
    obtain ⟨l,dl⟩ := plus d e
    obtain ⟨b,hb,choose⟩ := byj_choose w hk hm (rc_succ hd dl) (roc_live w hd dl)
    obtain ⟨c,hc,late⟩ := bb_middle_after w hb hd
    refine ⟨c,hc,?_⟩
    intro n hn nn cn
    obtain ⟨bn,dn,_⟩ := late n cn
    obtain ⟨r,_,cut,lr,_⟩ := choose n hn bn
    have original := cut
    obtain ⟨hr,_,z,_,_,_,_,rr,nz,_⟩ := cut
    obtain ⟨a,left⟩ := bo_exists w (bfs_keep w (bk_at_data w data hn) (bsm_test w hr))
      (rc_null am_refl) hn
    obtain ⟨_,v,_,right,_⟩ := bsm_packet w data hr rr hn nz
    obtain ⟨x,ma,_⟩ := am_total w (cd_axis w hm) a
    obtain ⟨y,mv,_⟩ := am_total w (cd_axis w hm) v
    obtain ⟨s,_,sq⟩ := cd_mul w hn hn
    have dr := within_trans w ⟨e,count_one w,dl⟩ lr
    exact ⟨r,a,original,left,x,s,s,ma,sq,am_one_left,(all r z n a v x y s hr dr rr hn nn dn nz left right ma mv sq).1⟩
  intro test m hm nm
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨b,hb,late⟩ := test j hj (aq_live w pm (ri_two_live w two) nm)
  refine ⟨b,hb,?_⟩
  intro n g x s hn nn bn full mg sq
  obtain ⟨r,a,⟨hr,nr,z,l,i,d,t,rr,nz,jk,tally,li,nd,tz⟩,left,small⟩ := late n hn nn bn
  obtain ⟨u,v,prime,right,box⟩ := bsm_packet w data hr rr hn nz
  have au := bsm_transfer w data hr rr hn nz left prime full
  obtain ⟨c,ja,_⟩ := am_total w (cd_axis w hj) a
  obtain ⟨y,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨f',ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨q,jg,_⟩ := am_total w (cd_axis w hj) g
  have bound := byj_bound w (bo_repeat_data w data) hk linear hj jk hr nr rr hn sq tally li nd tz right jv
  have whole := bo_signed w (bo_sum_data w (bo_repeat_data w data)) full
  refine bb_middle_half w two hm pm whole (count_mul w hn hn sq) mg jg ?_
  intro h' ss
  exact be_plus w (be_read w small ja sq am_one_left)
    (be_extent w (bk_upper w bound) (bq_box_mul w (be_self w hj) box ju jv))
    (ag_distrib w au ja ju jg) ss

#print axioms BYjInside
#print axioms byj_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
