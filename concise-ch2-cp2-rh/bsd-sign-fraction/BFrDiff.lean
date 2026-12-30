import BFrStride
import BFrFilterScan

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

/-- In the difference equation, the source is the sum of the output
    and the single spaced copy. Each of their signs may change. -/
theorem bfr_diff_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (diff : BSpDiff Q e o p F G)
    (hn : rc_count Q e o n)
    (orig : BOScan Q e o (BSmSize Q e o F) o n x)
    (stride : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o n y)
    (rest : BOScan Q e o (BSmSize Q e o G) o n z) :
    ∃ s, IntrinsicSum Q y z s ∧ Within Q e o x s := by
  have zero : rc_count Q e o o := rc_null am_refl
  have col := bk_stride w data hp.1 hp.2.1
  obtain ⟨b,c,r,s,ey,oc,bc,rz,xs⟩ := bfr_filter_scan w data col col out
    (count_one w) zero (be_self w (count_one w)) (be_self w zero)
    (fun i u v _ t hi ni iu iv _ it =>
      ⟨o,v,u,am_zero_left,am_one_left,(rc_add_zero w am_refl).mpr am_refl,
        diff i u v t hi ni iu iv it⟩) hn orig stride stride rest
  have yr := am_trans (am_congr w am_one_left ey am_refl am_refl)
    ((rc_add_zero w ((am_zero w oc).mpr (.inl am_refl))).mp bc)
  exact ⟨s,(ag_rows w (am_rev yr) am_refl am_refl).mp rz,xs⟩

/-- The preceding scan ends at q with 2q ≤ m. At a live m this
    gives strict descent even when the stride has not yet appeared. -/
theorem bfr_diff_half (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (two : IntrinsicSum Q e e d)
    (stride : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o m y) :
    ∃ q s, rc_count Q e o q ∧ Smaller Q e o q m ∧ am_mul Q e o d q s ∧
      Within Q e o s m ∧ BOScan Q e o (BSmSize Q e o F) o q y := by
  obtain ⟨q,u,hq,pq,um,read⟩ := bfr_stride w data hp.1 hp.2.1 hm stride
  obtain ⟨s,_,dq⟩ := cd_mul w (rc_succ (count_one w) two) hq
  have less := within_trans w (be_mono w hq (bh_two w two hp.1 hp.2.1 hp.2.2.1)
    (aq_comm w dq (cd_axis w hq)) (aq_comm w pq (cd_axis w hq))) um
  refine ⟨q,s,hq,?_,dq,less,read⟩
  obtain ⟨r,hr,sr⟩ := less
  obtain ⟨v,qr⟩ := (an_group w).reversible.toProbeSum.total q r
  have qv := az_rotate w ((ri_double w two).mp dq) qr sr
  refine ⟨v,count_add w hq hr qr,?_,qv⟩
  intro vo
  have qo := (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hr)
    ((ag_rows w am_refl am_refl vo).mp qr)).1
  exact nm (am_trans (am_rev ((rc_add_zero w vo).mp qv)) qo)

/-- A cap k on the difference through n gives a cap 2k on the
    source through the very same n. The factor is uniform over primes. -/
theorem bfr_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (diff : BSpDiff Q e o p F G) :
    BFrControl Q e o G F := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨d,rc_succ (count_one w) two,ri_two_live w two,?_⟩
  intro n k l _ hk _ dk cap m x y hm mn read lm
  refine row_count_descent w (fun m => ∀ x y, Within Q e o m n →
    BOScan Q e o (BSmSize Q e o F) o m x → am_mul Q e o l m y →
    Within Q e o x y) ?_ hm x y mn read lm
  intro m hm ih x y mn read lm
  rcases hs_row_cases w m o with mo|nm
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w mo read) (am_rev ((am_zero w lm).mpr (.inr mo))))⟩
  obtain ⟨u,stride⟩ := bo_exists w (bmag_size_data w (bk_stride w data hp.1 hp.2.1))
    (rc_null am_refl) hm
  obtain ⟨v,rest⟩ := bo_exists w (bmag_size_data w out) (rc_null am_refl) hm
  obtain ⟨z,uv,xz⟩ := bfr_diff_scan w data out hp diff hm read stride rest
  obtain ⟨q,s,hq,lt,dq,sm,old⟩ := bfr_diff_half w data hp hm nm two stride
  obtain ⟨a,_,lq⟩ := cd_mul w (count_mul w (rc_succ (count_one w) two) hk dk) hq
  obtain ⟨b,_,km⟩ := cd_mul w hk hm
  have ab := be_mono w hk sm (bhc_assoc w (aq_comm w dk (cd_axis w hk)) dq lq) km
  have ua := ih q hq lt u a (within_trans w ⟨q,hq,(ri_double w two).mp dq⟩
    (within_trans w sm mn)) old lq
  exact within_trans w xz (bds_harmonic_add w (within_trans w ua ab)
    (cap m v b hm mn rest km) uv ((ri_double w two).mp (bhc_assoc w dk km lm)))

/-- Move the cut through the actual passes. At each exchange, the
    remaining passes preserve the same one-stride difference. -/
theorem bfr_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (path : BORepeat Q e o F i G) :
    ∃ H, BORepeat Q e o (BSpCut Q e o p F) i H ∧
      BFrControl Q e o (BSpCut Q e o p G) H := by
  have all : BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BFrControl Q e o V W := by
    refine path (fun i G => BOData Q e o G ∧ ∀ r V, BORepeat Q e o (BSpCut Q e o p G) r V →
      ∀ k, IntrinsicSum Q i r k →
        ∃ W, BORepeat Q e o (BSpCut Q e o p F) k W ∧ BFrControl Q e o V W) ?_ ?_
    · intro j jo
      refine ⟨data,?_⟩
      intro r V later k jr
      have src := (bo_layer w (bsp_cut_data w data hp) later).2
      exact ⟨V,bsp_join w (bo_begin jo) later jr,
        bfr_agree w src src (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)⟩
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
    exact ⟨W,full,bfr_trans w (bfr_diff w (bo_layer w fromCut prior).2
      (bo_layer w toCut later).2 hp diff) prev⟩
  exact all.2 o _ (bo_begin am_refl) i ((rc_add_zero w am_refl).mpr am_refl)

#print axioms bfr_diff_scan
#print axioms bfr_diff_half
#print axioms bfr_diff
#print axioms bfr_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
