import BGrSize
import BGrMiddle
import BGrAlternate
import BGrNegative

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At every depth i, enough marks bound every power of all primes
    outside a fixed finite set. The negative extreme is kept signed. -/
theorem bgr_primes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (marks : BKMarks Q e o A B l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => BGrPower Q e o p G) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := bu_data w (bu_law w hA hB hh)
  have hi := (bo_layer w data path).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ij⟩ := plus i e
  have hj := rc_succ hi ij
  obtain ⟨s,js⟩ := plus j e
  have hs := rc_succ hj js
  obtain ⟨q,two⟩ := plus e e
  have iq := az_rotate w ij two js
  have qs : Within Q e o q s := ⟨i,hi,an_swap w iq⟩
  obtain ⟨u,sj⟩ := plus s j
  obtain ⟨v,uu⟩ := plus u u
  have hu := count_add w hs hj sj
  have hv := count_add w hu hu uu
  obtain ⟨t,ht,nt,all⟩ := count_common_multiple w hv
  have room := bk_margin w hA hB mask nh marks hj (bo_begin (n:=o) am_refl)
  refine bv_map (bv_join w (bv_keep hh nh) (bv_join w (bv_keep ht nt) room)) ?_
  rintro p hp ⟨keep,miss,margin⟩
  have vp : Within Q e o v p := by
    obtain ⟨a,ha,va|pa⟩ := rc_distance w hv hp.1
    · exact ⟨a,ha,va⟩
    exact (miss (all p hp.1 hp.2.1 ⟨a,ha,pa⟩)).elim
  have jp : Within Q e o j p := within_trans w ⟨s,hs,an_swap w sj⟩
    (within_trans w ⟨u,hu,uu⟩ vp)
  obtain ⟨b,hb,jb⟩ := jp
  have bj := an_swap w jb
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  rcases bgr_cases w hb bj (be_column_box w hA hB hh hp keep fp)
    (fun t => margin a t fp) with bound|⟨x,hx,xa,xp,bx⟩
  · obtain ⟨r,br⟩ := plus b e
    exact bgr_middle w hA hB hh hp keep fp path hb br
      (defect_assoc w br (an_swap w ij) bj) bound
  obtain ⟨r,t,hr,sr,rs,pt⟩ := bgr_size w hj hs two qs sj uu vp bj bx
  exact bgr_alternate w data (bu_start am_refl am_refl) hp path
    (rc_succ (count_one w) two) (an_swap w iq)
    (bgr_negative w hA hB hh hp keep fp hx xa xp hs hr sr rs pt)

#print axioms bgr_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
