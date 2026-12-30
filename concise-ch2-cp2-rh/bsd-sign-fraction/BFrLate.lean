import BFrTail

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

theorem bfr_tail_trans (w : rw_marked Q e o f M D P)
    (h₁ : BFrTail Q e o F G) (h₂ : BFrTail Q e o G H) : BFrTail Q e o F H := by
  obtain ⟨a,ha,na,left⟩ := h₁
  obtain ⟨b,hb,nb,right⟩ := h₂
  obtain ⟨c,hc,ba⟩ := cd_mul w hb ha
  refine ⟨c,hc,aq_live w ba nb na,?_⟩
  intro m hm
  obtain ⟨t,ht,first⟩ := left m hm
  obtain ⟨s,hs,last⟩ := right t ht
  refine ⟨s,hs,?_⟩
  intro n k l hn hk nk ck cap
  obtain ⟨t,ht,ak⟩ := cd_mul w ha hk
  exact last n t l hn ht (aq_live w ak na nk) (bhc_assoc w ba ak ck)
    (first n k t hn hk nk ak cap)

theorem bfr_tail_agree (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (_dst : BOData Q e o G) (same : BOAgree Q e o F G) :
    BFrTail Q e o F G := by
  have mag := bmag_size_data w src
  have eq : BOAgree Q e o (BSmSize Q e o G) (BSmSize Q e o F) :=
    fun i a b hi ni ia ib => am_rev (bcl_magnitudes w src same i b a hi ni ib ia)
  refine ⟨e,count_one w,am_one_live w,?_⟩
  intro b hb
  refine ⟨b,hb,?_⟩
  intro n k l _ _ _ ek cap m x y hm bm mn mx ly
  obtain ⟨z,mz⟩ := bo_exists w mag (rc_null am_refl) hm
  exact cap m x y hm bm mn (ba_fold_move w mz (am_rev (bo_forward w mag eq mx mz)))
    (am_move w ly (am_congr w ek am_one_left am_refl am_refl) am_refl am_refl)

theorem bfr_late_pair (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hb : rc_count Q e o b) :
    ∃ a, rc_count Q e o a ∧ Within Q e o b a ∧
      ∀ F, BOData Q e o F → ∀ m y z, rc_count Q e o m → Within Q e o a m →
      BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o m y →
      BOScan Q e o (BSmSize Q e o (BKStride Q e o (BKStride Q e o F p) p)) o m z →
      ∃ i j u v t, rc_count Q e o i ∧ rc_count Q e o j ∧ Within Q e o b i ∧
        Within Q e o b j ∧ am_mul Q e o p i u ∧ Within Q e o u m ∧
        am_mul Q e o p j v ∧ am_mul Q e o p v t ∧ Within Q e o t m ∧
        BOScan Q e o (BSmSize Q e o F) o i y ∧ BOScan Q e o (BSmSize Q e o F) o j z := by
  obtain ⟨c,hc,pb⟩ := cd_mul w hp hb
  obtain ⟨a,ha,pc⟩ := cd_mul w hp hc
  have bc := be_mono w hb (be_pos w hp np) (am_one_right w (cd_axis w hb)) (aq_comm w pb (cd_axis w hb))
  have ca := be_mono w hc (be_pos w hp np) (am_one_right w (cd_axis w hc)) (aq_comm w pc (cd_axis w hc))
  refine ⟨a,ha,within_trans w bc ca,?_⟩
  intro F src m y z hm am my mz
  obtain ⟨i,_,div,left⟩ := bfr_floor w src hp np hm my
  obtain ⟨r,_,next,sub⟩ := bfr_floor w (bk_stride w src hp np) hp np hm mz
  obtain ⟨j,_,last,right⟩ := bfr_floor w src hp np next.1 sub
  have bi := bwn_budget_floor w hp hb div pb (within_trans w ca am)
  have bj := bwn_budget_floor w hp hb last pb (bwn_budget_floor w hp hc next pc am)
  obtain ⟨hi,hu,_,u,pi',us⟩ := div
  obtain ⟨_,hh,_,s,ps,sx⟩ := next
  obtain ⟨hj,hv,_,v,pv,vr⟩ := last
  obtain ⟨t,_,pt⟩ := cd_mul w hp (count_mul w hp hj pv)
  exact ⟨i,j,u,v,t,hi,hj,bi,bj,pi',⟨_,hu,us⟩,pv,pt,
    within_trans w (be_mono w hp ⟨_,hv,vr⟩ pt ps) ⟨_,hh,sx⟩,left,right⟩

#print axioms bfr_tail_trans
#print axioms bfr_tail_agree
#print axioms bfr_late_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
