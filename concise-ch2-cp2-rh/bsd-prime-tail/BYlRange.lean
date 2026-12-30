import BYlCut
import BBMiddle
import BDsHarmonic
import BHCBase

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

/-- For each k, eventually the endpoint's own cutoff lies above k
    and its k-fold multiple fits inside the endpoint. The root part
    and the prime count part each use at most half the endpoint. -/
theorem byl_range (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n r x, rc_count Q e o n → Within Q e o b n →
      BYlCut Q e o n r → am_mul Q e o k r x → Within Q e o k r ∧ Within Q e o x n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨a,ha,pp⟩ := cd_mul w hp hp
  obtain ⟨m,hm,pk⟩ := cd_mul w hp hk
  obtain ⟨g,hg,mp⟩ := cd_mul w hm hp
  obtain ⟨t,gt⟩ := plus g e
  have ht := rc_succ hg gt
  obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
  obtain ⟨v,hv,ma⟩ := cd_mul w hm ha
  obtain ⟨c,hc,save⟩ := byj_sparse w hv
  obtain ⟨b,hb,late⟩ := bb_middle_after w hs hc
  refine ⟨b,hb,?_⟩
  rintro n r x hn bn ⟨q,u,l,p',a',d,root,qu,scan,hl,two',pp',al',ud⟩ kr
  obtain ⟨sn,cn,_⟩ := late n bn
  have tq := root.2.2 t s ht tt sn
  have gq := within_trans w ⟨e,count_one w,gt⟩ tq
  have eq := within_trans w (be_pos w ht (roc_live w hg gt)) tq
  have pm := grp.single two two'
  have al := am_move w al' (am_rev (am_congr w pp pp' pm pm)) am_refl am_refl
  have hd := count_mul w ha hl al
  have hu := rc_succ root.1 qu
  have hr := count_add w hu hd ud
  have km := be_mono w hk (be_pos w hp np) (am_one_right w (cd_axis w hk))
    (aq_comm w pk (cd_axis w hk))
  have mg := be_mono w hm (be_pos w hp np) (am_one_right w (cd_axis w hm)) mp
  refine ⟨within_trans w km (within_trans w mg (within_trans w gq
    (within_trans w ⟨e,count_one w,qu⟩ ⟨d,hd,ud⟩))),?_⟩
  obtain ⟨z,qq,zn⟩ := root.2.1
  obtain ⟨_,_,pq⟩ := cd_mul w hp root.1
  obtain ⟨_,_,gq'⟩ := cd_mul w hg root.1
  obtain ⟨_,_,mu⟩ := cd_mul w hm hu
  have up := bds_harmonic_add w (bo_inside w) eq qu (ad_right w grp two am_one_left am_one_left pq)
  have first := within_trans w (be_mono w hm up mu (bhc_assoc w mp pq gq'))
    (within_trans w (be_mono w root.1 gq (aq_comm w gq' (cd_axis w root.1)) qq) zn)
  obtain ⟨y,_,vl⟩ := cd_mul w hv hl
  have second := save n l y hn cn scan vl
  obtain ⟨_,_,mr⟩ := cd_mul w hm hr
  obtain ⟨_,_,pn⟩ := cd_mul w hp hn
  exact be_order w hp np (count_mul w hk hr kr) hn (bhc_assoc w pk kr mr) pn
    (bds_harmonic_add w first second (ag_distrib w ud mu (bhc_assoc w ma al vl) mr)
      (ad_right w grp two am_one_left am_one_left pn))

#print axioms byl_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
