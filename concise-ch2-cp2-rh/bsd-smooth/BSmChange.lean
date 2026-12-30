import BSmPrice
import BSmOuter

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

/-- The two weights differ by a single copy of each large prime
    contribution, for any common cofactor row. -/
theorem bsm_difference (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (other : BOData Q e o I)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (step : BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n y)
    (after : BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x)
    (before : BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u) : IntrinsicSum Q x y u := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have ok := bqr_test w ht nt
  have mid := bl_at_data w other (bfs_keep w (ba_ones w) ok) hn
  have out := bl_at_data w other (bfs_keep w (bl_data w data) ok) hn
  have first := (bqr_weight w hr rr cover only nz).mpr after
  have second := (bqr_weight w hr rr cover only nz).mpr step
  have final := (bqr_weight w hr rr cover only nz).mpr before
  exact bqr_sum w mid out (count_one w)
    (fun _ _ _ _ _ => bsm_row w data one other hr rr cover hn nz) first second final am_one_left

/-- The difference between the two complementary scans, with the
    cofactor layer fixed, equals all spacings with a large prime
    factor. The output includes mixed spacings. -/
theorem bsm_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (last : BOScan Q e o (BFsKeep Q o
      (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v)
    (after : BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x)
    (before : BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u) : IntrinsicSum Q x v u := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have ok := bqr_test w ht nt
  have next := bo_repeat_data w data
  have mid := bl_at_data w next (bfs_keep w (ba_ones w) ok) hn
  obtain ⟨a,step⟩ := bo_exists w mid (rc_null am_refl) hn
  have prime := (bqr_weight w hr rr cover only nz).mp step
  have va := bsm_outer w data hr rr hn nz last prime
  exact (ag_rows w am_refl (am_rev va) am_refl).mp
    (bsm_difference w data one next hr rr hn nz prime after before)

#print axioms bsm_difference
#print axioms bsm_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
