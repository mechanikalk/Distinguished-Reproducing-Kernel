import BFrFilterTailStep
import BFrUpgrade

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
variable {E₀ : X → Prop}

/-- The common factor is g = k m. The three terms cost at most
    (d s + s + 1)g, which fits p r g for s = r+1 and p ≤ r. -/
theorem bfr_filter_contract (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hd : rc_count Q e o d)
    (two : IntrinsicSum Q e e q) (dq : IntrinsicSum Q d q p)
    (hr : rc_count Q e o r) (pr : Within Q e o p r) (rs : IntrinsicSum Q r e s)
    (hg : rc_count Q e o g) (sg : am_mul Q e o s g h) (pg : am_mul Q e o p g j)
    (rj : am_mul Q e o r j k) (dy : am_mul Q e o d y u)
    (uv : IntrinsicSum Q u v i) (it : IntrinsicSum Q i t x)
    (yh : Within Q e o y h) (vh : Within Q e o v h) (tg : Within Q e o t g) :
    Within Q e o x k := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hs := rc_succ hr rs
  obtain ⟨a,ha,ds⟩ := cd_mul w hd hs
  obtain ⟨b,ea⟩ := plus e a
  obtain ⟨c,bs⟩ := plus b s
  obtain ⟨l,_,pl⟩ := cd_mul w hp hr
  have bound := be_cost w two dq hd hs (roc_live w hr rs) (.inr ⟨rs,pr⟩) ds ea bs pl
  obtain ⟨A',_,ag⟩ := cd_mul w ha hg
  obtain ⟨B',bg,_⟩ := am_total w (cd_axis w (count_add w (count_one w) ha ea)) g
  obtain ⟨C',cg,_⟩ := am_total w (cd_axis w (count_add w (count_add w (count_one w) ha ea) hs bs)) g
  obtain ⟨z,ut⟩ := plus u t
  have ua := be_mono w hd yh dy (bhc_assoc w ds sg ag)
  have zb := bds_harmonic_add w ua tg ut (ad_right w grp (an_swap w ea) ag am_one_left bg)
  have xc := bds_harmonic_add w zb vh (bp_swap w uv it ut) (ad_right w grp bs bg sg cg)
  have lg := am_compose w (aq_comm w pl (cd_axis w hr)) pg rj
  exact within_trans w xc (be_mono w hg bound
    (aq_comm w cg (cd_axis w hg)) (aq_comm w lg (cd_axis w hg)))

/-- One step moves the eventual input cap from (r+1) p k to r p k.
    The start of the usable band is independent of both r and k. -/
theorem bfr_filter_tail_reverse (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e q) (dq : IntrinsicSum Q d q p)
    (box : Box Q e o a d) (rel : BEFilter Q e o p a F G) : BFrTail Q e o G F := by
  have one := bk_stride w src hp np
  have second := bk_stride w one hp np
  refine bfr_tail_upgrade w dst (bfr_filter_reverse w src dst hp np ne hd two dq box rel)
    hp np ?_
  intro b hb
  obtain ⟨c,hc,bc,pair⟩ := bfr_filter_tail_step w src hp np hb
  refine ⟨c,hc,?_⟩
  intro n k l r s X' Y' _ hk _ pk hr pr rs sl rl band old m x N' hm cm mn first Ym
  obtain ⟨y,my⟩ := bo_exists w (bmag_size_data w one) (rc_null am_refl) hm
  obtain ⟨z,mz⟩ := bo_exists w (bmag_size_data w second) (rc_null am_refl) hm
  obtain ⟨t,mt⟩ := bo_exists w (bmag_size_data w dst) (rc_null am_refl) hm
  obtain ⟨u,v,i,h,dy,pz,uv,it,xh⟩ :=
    bfr_filter_scan w src one second dst hd hp box (be_self w hp) rel hm first my mz mt
  have hy := (biv_seen w my (fun _ _ _ _ _ hit => hit.1)).1
  have hz := (biv_seen w mz (fun _ _ _ _ _ hit => hit.1)).1
  have hv := count_mul w hp hz pz
  have hl := count_mul w hp hk pk
  have hs := rc_succ hr rs
  have hX := count_mul w hs hl sl
  obtain ⟨U',_,py'⟩ := cd_mul w hp hy
  obtain ⟨V',_,pv⟩ := cd_mul w hp hv
  obtain ⟨g,hg,km⟩ := cd_mul w hk hm
  obtain ⟨j,_,lm⟩ := cd_mul w hl hm
  obtain ⟨A',hA,sg⟩ := cd_mul w hs hg
  obtain ⟨B',_,Xm⟩ := cd_mul w hX hm
  have pg := bhc_assoc w pk km lm
  have pA := packet_commute w sg pg (bhc_assoc w sl lm Xm)
  obtain ⟨ub,vb⟩ := pair n X' m y z U' v V' B' hX old hm cm mn my mz py' pz pv Xm
  have ya := be_order w hp np hy hA py' pA ub
  have va := be_order w hp np hv hA pv pA vb
  exact within_trans w xh (bfr_filter_contract w hp hd two dq hr pr rs hg sg pg
    (bhc_assoc w rl lm Ym) dy uv it ya va (band m t g hm (within_trans w bc cm) mn mt km))

/-- Restore the original first-sum estimate on a later band. The
    upper cutoff never moves, even through the opposite displacement. -/
theorem bfr_filter_tail (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : CountPrime Q e o p) (ne : ¬ SameRow Q p q) (two : IntrinsicSum Q e e q)
    (_ha : Whole Q e o a) (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) :
    BFrTail Q e o G F := by
  obtain ⟨m,c,d,u,H,pp,hd,dq,bound,au,mid,first,second⟩ :=
    be_trace w src dst hp two ne box rel
  have me : ¬ SameRow Q m e := fun eq => hp.2.2.1
    (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl eq)).1
  exact bfr_tail_trans w (bfr_filter_tail_forward w dst mid hp two (be_neg w au box) first)
    (bfr_filter_tail_reverse w src mid (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
      me hd two dq bound second)

#print axioms bfr_filter_contract
#print axioms bfr_filter_tail_reverse
#print axioms bfr_filter_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
