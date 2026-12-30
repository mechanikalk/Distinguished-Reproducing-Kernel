import BFrBase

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

/-- Taking magnitudes commutes with inserting blank entries. -/
theorem bfr_floor (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hn : rc_count Q e o n)
    (read : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o n x) :
    ∃ m r, CountDivision Q e o p n m r ∧
      BOScan Q e o (BSmSize Q e o F) o m x := by
  have src := bmag_size_data w data
  have dst := bk_stride w src hp np
  obtain ⟨z,scan⟩ := bo_exists w dst (rc_null am_refl) hn
  refine bor_stride_read w src hp np hn (ba_fold_move w scan (am_rev (bo_forward w dst ?_ read scan)))
  rintro i a b hi ni ⟨ha,y,(⟨j,hj,pj,jy⟩|⟨no,yo⟩),sign⟩ ib
  · exact dst.2.2 i i a b hi ni am_refl (.inl ⟨j,hj,pj,ha,y,jy,sign⟩) ib
  have ao : SameRow Q a o := by
    rcases sign with ya|ay'
    · exact am_trans (am_rev ya) yo
    exact (rc_add_zero w yo).mp ay'
  exact dst.2.2 i i a b hi ni am_refl (.inr ⟨no,ao⟩) ib

theorem bfr_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hn : rc_count Q e o n)
    (read : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o n x) :
    ∃ i t, rc_count Q e o i ∧ am_mul Q e o p i t ∧ Within Q e o t n ∧
      BOScan Q e o (BSmSize Q e o F) o i x := by
  obtain ⟨i,r,⟨hi,hr,_,t,pi',tr⟩,first⟩ := bfr_floor w data hp np hn read
  exact ⟨i,t,hi,pi',⟨r,hr,tr⟩,first⟩

theorem bfr_trans (w : rw_marked Q e o f M D P)
    (h₁ : BFrControl Q e o F G) (h₂ : BFrControl Q e o G H) : BFrControl Q e o F H := by
  obtain ⟨a,ha,na,left⟩ := h₁
  obtain ⟨b,hb,nb,right⟩ := h₂
  obtain ⟨c,hc,ba⟩ := cd_mul w hb ha
  refine ⟨c,hc,aq_live w ba nb na,?_⟩
  intro n k l hn hk nk ck cap
  obtain ⟨t,ht,ak⟩ := cd_mul w ha hk
  exact right n t l hn ht (aq_live w ak na nk) (bhc_assoc w ba ak ck)
    (left n k t hn hk nk ak cap)

theorem bfr_agree (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (_dst : BOData Q e o G) (same : BOAgree Q e o F G) :
    BFrControl Q e o F G := by
  have mag := bmag_size_data w src
  have eq : BOAgree Q e o (BSmSize Q e o G) (BSmSize Q e o F) :=
    fun i a b hi ni ia ib => am_rev (bcl_magnitudes w src same i b a hi ni ib ia)
  refine ⟨e,count_one w,am_one_live w,?_⟩
  intro n k l _ _ _ ek cap m x y hm mn mx ly
  obtain ⟨z,mz⟩ := bo_exists w mag (rc_null am_refl) hm
  exact cap m x y hm mn (ba_fold_move w mz (am_rev (bo_forward w mag eq mx mz)))
    (am_move w ly (am_congr w ek am_one_left am_refl am_refl) am_refl am_refl)

#print axioms bfr_floor
#print axioms bfr_stride
#print axioms bfr_trans
#print axioms bfr_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
