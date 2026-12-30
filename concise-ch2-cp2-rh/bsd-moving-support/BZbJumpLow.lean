import BZbJump

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {F G : X → X → Prop} {A B h : X}

/-- A nonnegative scan on the divisors dominates every term already
    visited, even if the row has negative entries away from those divisors. -/
theorem bzb_jump_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (pn : CountDvd Q e o p n) (px : F p x)
    (pos : ∀ j v, rc_count Q e o j → ¬ SameRow Q j o →
      CountDvd Q e o j n → F j v → rc_count Q e o v)
    (scan : BOScan Q e o F n a q) (pa : Within Q e o p a) : Within Q e o x q := by
  refine (scan (fun i y => rc_count Q e o y ∧ (Within Q e o p i → Within Q e o x y))
    ?_ ?_).2 pa
  · intro i y io yo
    refine ⟨rc_null yo,?_⟩
    rintro ⟨d,hd,pd⟩
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp pd)).1).elim
  rintro i j y z hi ⟨hy,ih⟩ ij (⟨jn,v,jv,yv⟩|⟨miss,yz⟩)
  · have hv := pos j v (rc_succ hi ij) (roc_live w hi ij) jn jv
    refine ⟨count_add w hy hv yv,?_⟩
    intro pj
    rcases hs_row_cases w p j with eq|ne
    · have xv := data.2.2 p j x v hp.1 hp.2.1 eq px jv
      exact ⟨y,hy,(ag_rows w xv am_refl am_refl).mpr (an_swap w yv)⟩
    exact within_trans w (ih (bqh_back w ij pj ne)) ⟨v,hv,yv⟩
  refine ⟨count_move w hy yz,?_⟩
  intro pj
  have ne : ¬ SameRow Q p j := fun eq => miss (cd_move w pn eq am_refl)
  exact within_trans w (ih (bqh_back w ij pj ne))
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yz⟩

/-- A single finite exception works for all nonunits. The increment is
    exactly one at a prime, and a composite admits a proper prime divisor
    whose weight alone reaches the prescribed larger bound. -/
theorem bzb_jump_low (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hr : rc_count Q e o r) :
    ∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧ ∀ n q,
      rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
      BSpAvoid Q e o g n → BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q →
      Within Q e o e q ∧ (CountPrime Q e o n → SameRow Q q e) ∧
      (¬ CountPrime Q e o n → ∀ l, IntrinsicSum Q e r l → Within Q e o l q) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have weights := bl_data w (bo_repeat_data w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨s,rs⟩ := plus r e
  obtain ⟨g,hg,ng,lower⟩ := bzb_growth w hA hB mask (bo_more path ij) nh
    s (rc_succ hr rs) (roc_live w hr rs)
  refine ⟨g,hg,ng,?_⟩
  intro n q hn nn ne avoid proper
  rcases (bpg_prime w).1 n hn nn with prime|miss
  · obtain ⟨x,nx⟩ := weights.1 n hn nn
    obtain ⟨z,nz⟩ := (bo_repeat_data w weights).1 n hn nn
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have xe := bo_prime w weights (bl_weight_one w) (bo_more (bo_begin am_refl) oe) prime nx nz
    have qe := (an_group w).cancel (bin_add w weights hn nn nx proper nz) xe am_refl
    exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev qe)⟩,
      fun _ => qe,fun no => (no prime).elim⟩
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨x,px⟩ := weights.1 p hp.1 hp.2.1
  have sub : ∀ b, CountDvd Q e o b n → BSpAvoid Q e o g b :=
    fun _ bn q hq qb => avoid q hq (cd_trans w qb bn)
  have sx := ((lower p x hp.1 hp.2.1 (sub p pn) px).2 hp.2.2.1).2.1
  obtain ⟨a,_,an',scan⟩ := proper
  have pa := bqh_back w an' (divisor_within w hp.1 nn pn) (fun eq => miss (bpg_move w hp eq))
  have xq := bzb_jump_term w weights hp pn px (by
    intro b v hb nb bn bv
    rcases hs_row_cases w b e with eq|diff
    · exact count_move w (count_one w)
        (weights.2.2 e b e v (count_one w) (am_one_live w) (am_rev eq) (bl_weight_one w) bv)
    exact ((lower b v hb nb (sub b bn) bv).2 diff).1) scan pa
  have sq := within_trans w sx xq
  refine ⟨within_trans w ⟨r,hr,an_swap w rs⟩ sq,fun h => (miss h).elim,?_⟩
  intro _ l er
  have ls := (an_group w).single er (an_swap w rs)
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ls⟩ sq

#print axioms bzb_jump_term
#print axioms bzb_jump_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
