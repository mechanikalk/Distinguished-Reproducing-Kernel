import BWnBudgetBlock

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

/-- Write S for the cost scan. Its first three entries cost at most
    three copies of a. Each following block gives the recurrence
    2 S(4j+3) ≤ 6 a + S(j). -/
theorem bwn_budget_prefix (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (root : BWnRoot Q e o n r) (nr : am_mul Q e o n r a)
    (two : IntrinsicSum Q e e p) (three : IntrinsicSum Q p e d)
    (pp : am_mul Q e o p p m) (dp : am_mul Q e o d p k) (ka : am_mul Q e o k a b)
    (hj : rc_count Q e o j) :
    ∃ g i u v x y, am_mul Q e o m j g ∧ IntrinsicSum Q g d i ∧
      BOScan Q e o (BWnCost Q e o n) o j u ∧ BOScan Q e o (BWnCost Q e o n) o i v ∧
      am_mul Q e o p v x ∧ IntrinsicSum Q b u y ∧ Within Q e o x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have hd := rc_succ hp three
  have hm := count_mul w hp hp pp
  have data := bwn_cost_data w hn
  have dm := defect_assoc w three two ((ri_double w two).mp pp)
  refine rc_induct hj (fun l => ∃ g i u v x y, am_mul Q e o m l g ∧ IntrinsicSum Q g d i ∧
    BOScan Q e o (BWnCost Q e o n) o l u ∧ BOScan Q e o (BWnCost Q e o n) o i v ∧
    am_mul Q e o p v x ∧ IntrinsicSum Q b u y ∧ Within Q e o x y) ?_ ?_
  · intro l lo
    have ho : rc_count Q e o o := rc_null am_refl
    have od := ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
    obtain ⟨v,scan⟩ := bo_exists w data ho hd
    obtain ⟨t,ht,pa⟩ := cd_mul w hp (count_mul w hn root.1 nr)
    obtain ⟨s,x,y,_,os,ps,dt,xy⟩ := bwn_budget_block w hn ho hp ht
      (fun _ _ _ hi ni _ cost px => be_mono w hp (bwn_budget_initial w root nr hi ni cost) px pa)
      (bo_start am_refl am_refl) hd od scan
    have by' := am_congr w (bhc_assoc w dp pa ka) dt am_refl am_refl
    exact ⟨o,d,o,v,x,y,am_move w (am_zero_right w (cd_axis w hm)) am_refl (am_rev lo) am_refl,
      od,bo_start lo am_refl,scan,am_move w ps am_refl ((rc_add_zero w am_refl).mp (an_swap w os)) am_refl,
      (rc_add_zero w am_refl).mpr by',xy⟩
  rintro l q hl ⟨g,i,u,v,x,y,ml,gd,prev,old,pv,bu,xy⟩ lq
  have hi := count_add w (count_mul w hm hl ml) hd gd
  have hq := rc_succ hl lq
  obtain ⟨G,hG,mq⟩ := cd_mul w hm hq
  obtain ⟨I,Gd⟩ := plus G d
  have gm := ag_distrib w lq ml (am_one_right w (cd_axis w hm)) mq
  obtain ⟨t,hit⟩ := data.1 q hq (roc_live w hl lq)
  obtain ⟨U,read⟩ := bo_exists w data (rc_null am_refl) hq
  obtain ⟨V,scan⟩ := bo_exists w data (rc_null am_refl) (count_add w hG hd Gd)
  obtain ⟨h,z,vh,ph,zt⟩ := bwn_budget_four w hn hp (ri_two_live w two) pp hq mq
    (defect_assoc w gd dm gm) hi hit old (bp_swap w gm Gd gd) scan
  obtain ⟨H,pV,_⟩ := am_total w (cd_axis w hp) V
  obtain ⟨Y,bU⟩ := plus b U
  exact ⟨G,I,U,V,H,Y,mq,Gd,read,scan,pV,bU,bds_harmonic_add w xy zt
    (ag_distrib w vh pv ph pV) (defect_assoc w bu (bk_next w data hl lq prev hit read) bU)⟩

/-- The same positive multiplier works at every endpoint, including zero. -/
theorem bwn_budget (w : rw_marked Q e o f M D P) :
    ∃ K, rc_count Q e o K ∧ ¬ SameRow Q K o ∧ ∀ n r a b s, rc_count Q e o n →
      BWnRoot Q e o n r → am_mul Q e o n r a → am_mul Q e o K a b →
      BOScan Q e o (BWnCost Q e o n) o n s → Within Q e o s b := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨d,three⟩ := plus p e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hd := rc_succ hp three
  obtain ⟨m,hm,pp⟩ := cd_mul w hp hp
  obtain ⟨k,hk,dp⟩ := cd_mul w hd hp
  refine ⟨k,hk,aq_live w dp (roc_live w hp three) np,?_⟩
  intro n r a b s hn root nr ka scan
  obtain ⟨g,i,u,v,x,y,mn,gd,read,old,pv,bu,xy⟩ :=
    bwn_budget_prefix w hn root nr two three pp dp ka hn
  have ng := be_mono w hn (be_pos w hm (aq_live w pp np np))
    (am_one_right w (cd_axis w hn)) (aq_comm w mn (cd_axis w hn))
  have data := bwn_cost_data w hn
  have uv := (bsz_flat_mono w data (by
    rintro _ _ _ _ ⟨_,_,_,div,rt,qr⟩
    exact count_mul w div.1 rt.1 qr) hn (count_add w (count_mul w hm hn mn) hd gd)
    (within_trans w ng ⟨d,hd,gd⟩) read old).2
  have su := bo_prefix w am_refl (fun i j h k hi ni _ => data.2.2 i j h k hi ni)
    scan read am_refl
  obtain ⟨t,uu⟩ := plus u u
  have ub := be_skip w uu bu (within_trans w
    (bds_harmonic_add w uv uv uu ((ri_double w two).mp pv)) xy)
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr su⟩ ub

#print axioms bwn_budget_prefix
#print axioms bwn_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
