import BXyZeroSum
import BWsLower
import BEColumnPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z A B : X}

/-- If at most half the period survives, the comparison s l ≤ m l + s v
    forces l ≤ 2v. Only the positive period is cancelled. -/
theorem bxy_zero_half (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hl : rc_count Q e o l)
    (hv : rc_count Q e o v) (two : IntrinsicSum Q e e r)
    (rm : am_mul Q e o r m z) (small : Within Q e o z s)
    (sl : am_mul Q e o s l a) (ml : am_mul Q e o m l b) (sv : am_mul Q e o s v c)
    (bc : IntrinsicSum Q b c d) (ad : Within Q e o a d)
    (rv : am_mul Q e o r v y) : Within Q e o l y := by
  have hr := rc_succ (count_one w) two
  have axis := cd_axis w hr
  obtain ⟨u,ra,_⟩ := am_total w axis a
  obtain ⟨i,rb,_⟩ := am_total w axis b
  obtain ⟨j,rc,_⟩ := am_total w axis c
  obtain ⟨k,rd,_⟩ := am_total w axis d
  obtain ⟨x,aj⟩ := (an_group w).reversible.toProbeSum.total a j
  have ia := be_mono w hl small (aq_comm w (am_compose w rm ml rb) (cd_axis w hl))
    (aq_comm w sl (cd_axis w hl))
  have ux := within_trans w (be_mono w hr ad ra rd)
    (bds_harmonic_add w ia (bo_inside w) (ag_distrib w bc rb rc rd) aj)
  exact be_order w hs ns hl (count_mul w hr hv rv) sl (packet_commute w rv sv rc)
    (be_skip w ((ri_double w two).mp ra) (an_swap w aj) ux)

/-- A blank retained prime has entry −p at p² on the original column.
    Clearing the negative weight at that same index gives l/p. -/
theorem bxy_zero_entry (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (ht : rc_count Q e o t)
    (nt : ¬ SameRow Q t o) (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (pt : ¬ CountDvd Q e o p t)
    (blank : ∀ v, BUCoeff Q e o A B h p v → SameRow Q v o)
    (pp : am_mul Q e o p p d) (dl : CountDvd Q e o d l)
    (read : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o
      (BSpRough Q e o t (BUCoeff Q e o A B h)))) l d y) : am_mul Q e o p y l := by
  have src := bu_data w law
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have pe := am_one_right w (cd_axis w hp.1)
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨b,db⟩ := src.1 d hd nd
  obtain ⟨i,j,pi',aa,bi⟩ := be_column_pair w law hp ph pa (count_one w) pe pp
    (bu_start am_refl am_refl) pa db
  have bp := (ag_rows w am_refl (am_congr w pi' pe am_refl am_refl)
    ((am_zero w aa).mpr (.inl (blank a pa)))).mp bi
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  have avoid : BSpAvoid Q e o t d :=
    fun q hq qd qt => pt (cd_move w qt (am_rev (bnp_power_prime w hp pow hq qd)) am_refl)
  obtain ⟨q,hq,dq⟩ := dl
  obtain ⟨v,_,qp⟩ := cd_mul w hq hp.1
  have out := bnp_part w (bnp_flip w (bnp_only w (bsp_rough_data w src ht nt))) hl
  have vy := out.2.2 d d v y hd nd am_refl
    (.inr ⟨q,p,hq,dq,⟨b,.inl ⟨⟨p,r,hp,pow,ri_two_live w two⟩,.inr ⟨avoid,db⟩⟩,bp⟩,
      .inl ⟨hp.1,qp⟩⟩) read
  exact am_move w (bhc_assoc w pp (aq_comm w qp (cd_axis w hp.1)) dq) am_refl vy am_refl

/-- All prime divisors of this period have blank entries and avoid
    both exclusions. Their squares alone supply a half unit of negative
    weight in the original restricted row, without a fading hypothesis. -/
theorem bxy_zero (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (clean : BSpAvoid Q e o t s) (keep : BSpAvoid Q e o h s)
    (zeros : ∀ p, CountPrime Q e o p → CountDvd Q e o p s →
      ∀ v, BUCoeff Q e o A B h p v → SameRow Q v o)
    (scan : BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s m)
    (two : IntrinsicSum Q e e r) (rm : am_mul Q e o r m z) (small : Within Q e o z s) :
    BWsHit Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) r := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have src := bnp_only w (bsp_rough_data w (bu_data w law) ht nt)
  obtain ⟨n,hn,ss⟩ := cd_mul w hs hs
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  have out := bnp_part w (bnp_flip w src) hl
  obtain ⟨v,read⟩ := bo_exists w out (rc_null am_refl) hn
  have hv := (biv_seen w read (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨a,_,sl⟩ := cd_mul w hs hl
  obtain ⟨b,_,ml⟩ := cd_mul w (bmo_hits w scan).1 hl
  obtain ⟨c,_,sv⟩ := cd_mul w hs hv
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨y,_,rv⟩ := cd_mul w (rc_succ (count_one w) two) hv
  refine ⟨n,l,v,y,hn,hl,nl,cover,bnp_charge w hl cover read,rv,
    bxy_zero_half w hs ns hl hv two rm small sl ml sv bc ?_ rv⟩
  refine bxy_zero_sum w hs ns hl m _ v a b c d scan out
    (fun _ _ _ _ => bnp_count w) read ?_ sl ml sv bc
  intro p hp ps u pp
  have un := be_both w hp.1 hs (divisor_within w hp.1 ns ps) pp ss
  have ul := cover u (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1) un
  exact ⟨un,fun _ => bxy_zero_entry w law ht nt hl hp (keep p hp ps) (clean p hp ps)
    (zeros p hp ps) pp ul⟩

#print axioms bxy_zero_half
#print axioms bxy_zero_entry
#print axioms bxy_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
