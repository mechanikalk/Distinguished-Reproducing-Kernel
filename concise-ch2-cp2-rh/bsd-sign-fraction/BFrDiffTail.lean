import BFrUpgrade
import BFrDiff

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

/-- The earlier cap is (r+1)·2k. At the stride we use 2i ≤ m,
    leaving at most (r+1)·km. Adding km still fits 2r·km for r ≥ 2. -/
theorem bfr_diff_contract (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k l) (hr : rc_count Q e o r) (dr : Within Q e o d r)
    (rs : IntrinsicSum Q r e s) (sl : am_mul Q e o s l x) (rl : am_mul Q e o r l y)
    (hi : rc_count Q e o i) (hm : rc_count Q e o m)
    (di : am_mul Q e o d i a) (am : Within Q e o a m)
    (xi : am_mul Q e o x i b) (km : am_mul Q e o k m g) (ym : am_mul Q e o y m z)
    (ub : Within Q e o u b) (vg : Within Q e o v g) (uv : IntrinsicSum Q u v c) :
    Within Q e o c z := by
  have hd := rc_succ (count_one w) two
  have hl := count_mul w hd hk dk
  have hs := rc_succ hr rs
  have hg := count_mul w hk hm km
  obtain ⟨j,_,li⟩ := cd_mul w hl hi
  have jg := be_mono w hk am (bhc_assoc w (aq_comm w dk (cd_axis w hk)) di li) km
  obtain ⟨q,_,sg⟩ := cd_mul w hs hg
  have bq := be_mono w hs jg (bhc_assoc w sl li xi) sg
  obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨h,_,tg⟩ := cd_mul w (rc_succ hs st) hg
  have ch := bds_harmonic_add w (within_trans w ub bq) vg uv
    (ad_right w (an_group w) st sg am_one_left tg)
  obtain ⟨a',_,rd⟩ := cd_mul w hr hd
  have ta := bds_harmonic_add w (bo_inside w) dr (az_rotate w rs two st)
    ((ri_double w two).mp (aq_comm w rd (cd_axis w hd)))
  obtain ⟨b',_,lm⟩ := cd_mul w hl hm
  have ag := am_compose w rd (bhc_assoc w dk km lm) (bhc_assoc w rl lm ym)
  exact within_trans w ch (be_mono w hg ta
    (aq_comm w tg (cd_axis w hg)) (aq_comm w ag (cd_axis w hg)))

/-- A bound beginning at b suffices. Move the first usable endpoint
    forward before asking for either the final endpoint or the cap. -/
theorem bfr_diff_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (diff : BSpDiff Q e o p F G) :
    BFrTail Q e o G F := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  refine bfr_tail_upgrade w out (bfr_diff w data out hp diff) hd (ri_two_live w two) ?_
  intro b hb
  obtain ⟨a,ha,ba,late⟩ := bfr_late_pair w hp.1 hp.2.1 hb
  refine ⟨a,ha,?_⟩
  intro n k l r s x y _ hk _ dk hr dr rs sl rl cap old m t z hm am mn read ym
  have col := bk_stride w data hp.1 hp.2.1
  obtain ⟨u,stride⟩ := bo_exists w (bmag_size_data w col) (rc_null am_refl) hm
  obtain ⟨v,rest⟩ := bo_exists w (bmag_size_data w out) (rc_null am_refl) hm
  obtain ⟨c,uv,tc⟩ := bfr_diff_scan w data out hp diff hm read stride rest
  obtain ⟨u',second⟩ := bo_exists w (bmag_size_data w (bk_stride w col hp.1 hp.2.1))
    (rc_null am_refl) hm
  obtain ⟨i,_,_,_,_,hi,_,bi,_,pi',pm,_,_,_,first,_⟩ := late F data m u u' hm am stride second
  obtain ⟨a',_,di⟩ := cd_mul w hd hi
  have dm := within_trans w (be_mono w hi (bh_two w two hp.1 hp.2.1 hp.2.2.1)
    (aq_comm w di (cd_axis w hi)) (aq_comm w pi' (cd_axis w hi))) pm
  have im := within_trans w ⟨i,hi,(ri_double w two).mp di⟩ dm
  obtain ⟨b',_,xi⟩ := cd_mul w (count_mul w (rc_succ hr rs) (count_mul w hd hk dk) sl) hi
  obtain ⟨g,_,km⟩ := cd_mul w hk hm
  exact within_trans w tc (bfr_diff_contract w two hk dk hr dr rs sl rl hi hm di dm xi km ym
    (old i u b' hi bi (within_trans w im mn) first xi)
    (cap m v g hm (within_trans w ba am) mn rest km) uv)

/-- Exchange the cut and every pass on the same late band. The end
    of the band stays fixed during all the exchanges. -/
theorem bfr_cut_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (path : BORepeat Q e o F i G) :
    ∃ H, BORepeat Q e o (BSpCut Q e o p F) i H ∧
      BFrTail Q e o (BSpCut Q e o p G) H := by
  have all : BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BFrTail Q e o V W := by
    refine path (fun i G => BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BFrTail Q e o V W) ?_ ?_
    · intro j jo
      refine ⟨data,?_⟩
      intro r V later k jr
      have src := (bo_layer w (bsp_cut_data w data hp) later).2
      exact ⟨V,bsp_join w (bo_begin jo) later jr,
        bfr_tail_agree w src src (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)⟩
    rintro j l U ⟨src,ih⟩ jl
    refine ⟨bo_repeat_data w src,?_⟩
    intro r V later k lr
    have fromCut := bo_repeat_data w (bsp_cut_data w src hp)
    have toCut := bsp_cut_data w (bo_repeat_data w src) hp
    obtain ⟨Y,prior,diff⟩ := bge_walk w fromCut toCut hp (bsp_cut_div w src hp) later
    obtain ⟨s,er⟩ := (an_group w).reversible.toProbeSum.total e r
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have js := an_swap w (defect_assoc w (an_swap w er) (an_swap w jl) (an_swap w lr))
    obtain ⟨W,full,prev⟩ := ih s Y (bsp_join w (bo_more (bo_begin am_refl) oe) prior er) k js
    exact ⟨W,full,bfr_tail_trans w (bfr_diff_tail w (bo_layer w fromCut prior).2
      (bo_layer w toCut later).2 hp diff) prev⟩
  exact all.2 o _ (bo_begin am_refl) i ((rc_add_zero w am_refl).mpr am_refl)

#print axioms bfr_diff_contract
#print axioms bfr_diff_tail
#print axioms bfr_cut_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
