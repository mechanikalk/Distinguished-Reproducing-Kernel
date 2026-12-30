import BSmSplit
import BSmShift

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

/-- Every spacing with a prime above r contributes once to the scan
    of the next layer at those primes. This accounts for all multiples,
    with the same signs as in the original divisor pass. -/
theorem bsm_outer (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (last : BOScan Q e o (BFsKeep Q o
      (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v)
    (primes : BOScan Q e o (BLAt Q e o (BODiv Q e o G)
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u) :
    SameRow Q v u := by
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have coeff := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  have src := bl_at_data w data (bo_repeat_data w coeff) hn
  obtain ⟨x,raw⟩ := bo_exists w src (rc_null am_refl) hn
  have vx := bsm_factor w data hr rr ht nt cover only hn nz last raw
  exact am_trans vx (bsm_shift w data coeff hn raw
    ((bqr_weight w hr rr cover only nz).mpr primes))

/-- The entire earlier spacing scan over large prime factors is thus
    the same contribution as a single copy of the new prime increment. -/
theorem bsm_transfer (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (first : BOScan Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a)
    (primes : BOScan Q e o (BLAt Q e o (BODiv Q e o G)
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u)
    (full : BOTotal Q e o (BODiv Q e o G) n x) : IntrinsicSum Q a u x := by
  have right := bfs_keep w (bk_at_data w data hn) (bfs_neg (bsm_test w hr))
  obtain ⟨v,last⟩ := bo_exists w right (rc_null am_refl) hn
  exact (ag_rows w am_refl (bsm_outer w data hr rr hn nz last primes) am_refl).mp
    (bsm_split w data hr hn first last full)

#print axioms bsm_outer
#print axioms bsm_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
