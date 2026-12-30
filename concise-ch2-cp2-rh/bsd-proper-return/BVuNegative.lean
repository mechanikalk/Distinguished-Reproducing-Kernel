import BVuLast
import BDvNegative
import BSzRest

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

/-- Recurrence of the next full pass suffices for a strict reversal.
    The first nonzero coefficient and its double sum are both units. -/
theorem bvu_negative (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BInFirst Q e o G r) (recur : BExRecur Q e o (BODiv Q e o G)) :
    ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧
      BOTotal Q e o G n v ∧ Smaller Q e o v o := by
  obtain ⟨a,ra⟩ := data.1 r hr nr
  have na := fun ao => am_one_live w (am_trans (am_rev (first.2 a ra)) ao)
  obtain ⟨_,n,v,g,hn,nn,_,nv,hg,ng,neg⟩ := bdv_negative w data recur hr nr ra na
  have first := bin_prefix w hr nr (bin_prefix w hr nr first)
  have sums := bo_sum_data w (bo_sum_data w data)
  rcases bds_bound w (.inl hn) hr with rn|⟨d,hd,nd⟩
  · exact ⟨n,v,hn,rn,nv,g,hg,ng,neg⟩
  have hv : rc_count Q e o v := by
    rcases hs_row_cases w d o with eq|miss
    · obtain ⟨y,ry⟩ := sums.1 r hr nr
      have vy := sums.2.2 n r v y hn nn ((rc_add_zero w eq).mp nd) nv ry
      exact count_move w (count_one w) (am_rev (am_trans vy (first.2 y ry)))
    exact rc_null (first.1 n v hn nn ⟨d,hd,miss,nd⟩ nv)
  exact (ng (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hg) neg).2).elim

/-- The stopped double sum is strictly positive from the first
    unit onward. A zero total would force that very unit to vanish. -/
theorem bvu_weight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (pow : rpow_at Q e o q i r) (states : BInStack Q e o (BAOnes Q e) i W)
    (rn : Within Q e o r n) (nx : BOTotal Q e o (BSzKeep Q e o W W) n x) :
    Smaller Q e o o x := by
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow q).1 am_refl)
  have first := (bin_threshold w two prime (ba_ones w) am_refl states pow).1
  have data := (bin_layer w (ba_ones w) states).2
  have keep := bsz_keep w data data
  obtain ⟨v,rv⟩ := (bin_data w data).1 r hr nr
  have stop : BSzStop Q e o W r := ⟨v,rv,bsz_blank w
    (fun d u hd nd _ lt => first.1 d u hd nd lt) rv⟩
  have pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o →
      BSzKeep Q e o W W a b → rc_count Q e o b := by
    rintro a b ha na (⟨_,ab⟩|⟨_,bo⟩)
    · exact bsz_pos w states a b ha na ab
    exact rc_null bo
  have sums := fun a b (_ : rc_count Q e o a) (_ : ¬ SameRow Q a o)
    (read : BOScan Q e o (BSzKeep Q e o W W) o a b) => bsz_div_scan w pos read
  refine ⟨x,bsz_div_scan w sums nx,?_,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩
  intro xo
  obtain ⟨a,ra⟩ := data.1 r hr nr
  obtain ⟨b,rb⟩ := (bo_sum_data w keep).1 r hr nr
  have dvd := cd_zero w hr am_refl
  have bo := bsz_scan_zero w (bo_sum_data w keep) sums nx xo hr nr dvd rn rb
  have ao := bsz_scan_zero w keep pos rb bo hr nr dvd (bo_inside w) (v:=a) (.inl ⟨stop,ra⟩)
  exact am_one_live w (am_trans (am_rev (first.2 a ra)) ao)

/-- At one endpoint chosen before the multiplicity reading, the
    signed remainder outweighs all the stopped contributions. -/
theorem bvu_excess (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BInFirst Q e o G r) (recur : BExRecur Q e o (BODiv Q e o G))
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q) (pow : rpow_at Q e o q i r) :
    ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧ BOTotal Q e o G n v ∧
      Smaller Q e o v o ∧ ∀ W, BInStack Q e o (BAOnes Q e) i W →
        ∃ x y, BOTotal Q e o (BSzKeep Q e o W W) n x ∧
          BOTotal Q e o (BSzRest Q e o W G) n y ∧ Smaller Q e o o x ∧ IntrinsicSum Q x y v := by
  obtain ⟨n,v,hn,rn,nv,neg⟩ := bvu_negative w data hr nr first recur
  refine ⟨n,v,hn,rn,nv,neg,?_⟩
  intro W states
  have weights := (bin_layer w (ba_ones w) states).2
  obtain ⟨x,nx⟩ := bo_exists w (bo_sum_data w (bsz_keep w weights weights)) (rc_null am_refl) hn
  obtain ⟨y,ny⟩ := bo_exists w (bo_sum_data w (bsz_rest w weights data)) (rc_null am_refl) hn
  exact ⟨x,y,nx,ny,bvu_weight w two prime pow states (by obtain ⟨a,ha,_,ra⟩ := rn; exact ⟨a,ha,ra⟩) nx,
    bsz_totals w weights data nx ny nv⟩

#print axioms bvu_negative
#print axioms bvu_weight
#print axioms bvu_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
