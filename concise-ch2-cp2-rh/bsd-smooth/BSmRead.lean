import BSmChange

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

/-- Reproducing the change measured from the spacings is exactly a
    comparison of the two double totals at this endpoint. -/
theorem bsm_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (other : BOData Q e o I)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (left : BOTotal Q e o (BDsPass Q e o (BODiv Q e o G)
      (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e))) n a)
    (right : BOTotal Q e o (BDsPass Q e o I
      (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e))) n b)
    (last : BOScan Q e o (BFsKeep Q o
      (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v)
    (after : BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x)
    (before : BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u) :
    IntrinsicSum Q x v u ↔ SameRow Q a b := by
  have keep := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  have atA := (bqr_weight w hr rr cover only nz).mp
    (bds_fold w (bo_repeat_data w data) keep hn left)
  have atB := (bqr_weight w hr rr cover only nz).mp (bds_fold w other keep hn right)
  have va := bsm_outer w data hr rr hn nz last atA
  have xb := bsm_difference w data one other hr rr hn nz atB after before
  exact ⟨fun xv => am_trans (am_rev va) ((an_group w).cancel xv xb am_refl),
    fun ab => (ag_rows w am_refl (am_rev (am_trans va ab)) am_refl).mp xb⟩

#print axioms bsm_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
