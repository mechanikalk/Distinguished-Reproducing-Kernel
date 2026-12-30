import BSmPrior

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

/-- Check both specified families at once. This statement recovers
    both picks for these exact final spans and marks, without imposing
    an order on the second pick. -/
theorem bsm_pair (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j) :
    (BVPick Q e o A B i C H ∧
      BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q H a c)) ↔
    ∃ b, rc_count Q e o b ∧
      ∀ r z n v x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o n z →
        BOScan Q e o (BFsKeep Q o
            (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
        BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
        ∃ u, IntrinsicSum Q x v u ∧
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                CountRead Q e o (BVLeft Q e o A B p H) m y s)) n) o n u ∧
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c) ∧
                CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have next := bo_more path ij
  have out := bo_repeat_data w data
  have unit := bk_unit w (bu_start am_refl am_refl) next
  constructor
  · rintro ⟨pick,more⟩
    obtain ⟨d,hd,old⟩ := (bsm_prior w sol ee kc lc hA hB mask nh path).mp pick
    obtain ⟨l,hl,new⟩ := (bsm_places w sol ee kc lc hA hB mask nh next out unit).mp more
    obtain ⟨b,hb,both⟩ := bb_middle_after w hd hl
    refine ⟨b,hb,?_⟩
    intro r z n v x hr br rr hn nz last after
    obtain ⟨dr,lr,_⟩ := both r br
    obtain ⟨u,xv,test⟩ := old r z n v x hr dr rr hn nz last after
    exact ⟨u,xv,test,new r z n x hr lr rr hn nz after⟩
  rintro ⟨b,hb,both⟩
  constructor
  · refine (bsm_prior w sol ee kc lc hA hB mask nh path).mpr ⟨b,hb,?_⟩
    intro r z n v x hr br rr hn nz last after
    obtain ⟨u,xv,test,_⟩ := both r z n v x hr br rr hn nz last after
    exact ⟨u,xv,test⟩
  refine (bsm_places w sol ee kc lc hA hB mask nh next out unit).mpr ⟨b,hb,?_⟩
  intro r z n x hr br rr hn nz after
  have outside := bfs_keep w (bk_at_data w data hn) (bfs_neg (bsm_test w hr))
  obtain ⟨v,last⟩ := bo_exists w outside (rc_null am_refl) hn
  obtain ⟨_,_,_,test⟩ := both r z n v x hr br rr hn nz last after
  exact test

#print axioms bsm_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
