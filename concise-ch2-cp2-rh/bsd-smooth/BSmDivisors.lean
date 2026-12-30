import BQrReturn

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

/-- Through the returned square, counting the prime divisors above
    the cover gives the exact indicator for a spacing outside the cover.
    The spacing itself can be composite. -/
theorem bsm_divisors (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dz : Within Q e o d z)
    (read : BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) (BAOnes Q e) d x)
    (sum : BODiv Q e o (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) d y) :
    SameRow Q x y := by
  have ones := ba_ones w
  have fac : BBFactors Q e o (BAOnes Q e) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ xe ye ze =>
    am_move w am_one_left (am_rev xe) (am_rev ye) (am_rev ze)
  have coeff := bfs_keep w ones (bqr_test w ht nt)
  obtain ⟨a,pass⟩ := (bds_data w ones coeff).1 d hd nd
  exact am_trans (bqr_term w ones fac hr rr ht nt cover hd nd dz read pass)
    (ba_fold_column w coeff hd nd (bo_inside w) pass sum)

/-- The auxiliary multiple disappears when all and only the small
    primes divide it. The inner test concerns every prime factor. -/
theorem bsm_inner
    (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r) :
    BFsInside Q e o t d ↔ ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r :=
  ⟨fun hit p hp pd => only p hp (hit p hp pd),
    fun hit p hp pd => cover p hp.1 hp.2.1 (hit p hp pd)⟩

#print axioms bsm_divisors
#print axioms bsm_inner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
