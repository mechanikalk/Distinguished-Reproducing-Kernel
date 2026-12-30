import BSmReturn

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

/-- If n ≤ r j, a spacing above r reads only entries through j.
    The same representatives work in the restricted scan. -/
theorem brm_copy (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hj : rc_count Q e o j) (rj : am_mul Q e o r j l)
    (nl : Within Q e o n l) (cover : BACovers Q e o j t)
    (hp : CountPrime Q e o p) (large : ¬ Within Q e o p r)
    (read : BKAt Q e o G n p x) :
    BKAt Q e o (BFsKeep Q o (BFsInside Q e o t) G) n p x := by
  obtain ⟨d,hd,rd|pd⟩ := rc_distance w hr hp.1
  · obtain ⟨v,_,jp⟩ := cd_mul w hj hp.1
    have lv := be_mono w hj ⟨d,hd,rd⟩ (aq_comm w rj (cd_axis w hj)) jp
    refine bqr_scan w ?_ read
    intro i a _ _ in' scan
    refine bqr_scan w ?_ scan
    rintro k y hk nk ki (⟨q,hq,pq,qy⟩|miss)
    · have qj := be_order w hp.1 hp.2.1 hq hj pq (aq_comm w jp (cd_axis w hp.1))
        (within_trans w ki (within_trans w in' (within_trans w nl lv)))
      have nq : ¬ SameRow Q q o := fun qo => nk ((am_zero w pq).mpr (.inr qo))
      exact .inl ⟨q,hq,pq,.inl ⟨fun _ _ hit => cd_trans w hit (cover q hq nq qj),qy⟩⟩
    exact .inr miss
  exact (large ⟨d,hd,pd⟩).elim

/-- All large-prime contributions together satisfy the absolute
    bound on n ≤ r j for every fixed j. No fading of G is assumed. -/
theorem brm_short (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ j, rc_count Q e o j →
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ r z l n u x s,
        rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z → am_mul Q e o r j l →
        rc_count Q e o n → Within Q e o b n → Within Q e o n z → Within Q e o n l →
        BOScan Q e o (BSmSize Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n u →
        am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s := by
  intro j hj m hm nm
  obtain ⟨t,ht,nt,cover,_⟩ := bqr_cover w hj
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have kept := bfs_keep w data (bfs_inside w ht)
  have good := (bfs_order w hA hB mask path ht nt o).mpr am_refl
  have thin := (bfs_thin w kept (bo_begin am_refl)).mp good
  obtain ⟨b,hb,late⟩ := bsm_absolute w kept thin hm nm
  refine ⟨b,hb,?_⟩
  intro r z l n u x s hr br rr rj hn bn nz nl read mu sq
  refine late r z n u x s hr br rr hn bn nz ?_ mu sq
  refine bqr_scan w ?_ read
  rintro p y hp np _ ⟨hy,v,⟨a,c,pa,pc,ac⟩,sign⟩
  refine ⟨hy,v,?_,sign⟩
  rcases pa with hit|miss
  · exact ⟨a,c,.inl hit,brm_copy w hr hj rj nl cover hit.1.1 hit.1.2 pc,ac⟩
  obtain ⟨d,pd⟩ := (bk_at_data w kept hn).1 p hp np
  exact ⟨a,d,.inr miss,pd,am_move w am_zero_left (am_rev miss.2) am_refl
    (am_rev ((am_zero w ac).mpr (.inl miss.2)))⟩

#print axioms brm_copy
#print axioms brm_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
