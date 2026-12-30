import BQrPrime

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

/-- A change in description that preserves each reading through the
    endpoint leaves the very same scan, including its representatives. -/
theorem bqr_scan (w : rw_marked Q e o f M D P)
    (same : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n → F d x → G d x)
    (orig : BOScan Q e o F o n u) : BOScan Q e o G o n u := by
  refine orig (fun d x => Within Q e o d n → BOScan Q e o G o d x) ?_ ?_ (bo_inside w)
  · exact fun _ _ ho xo _ => bo_start ho xo
  intro a b v y ha prev ab step bn
  refine bo_next ha (prev (within_trans w ⟨e,count_one w,ab⟩ bn)) ab ?_
  rcases step with ⟨hit,x,read,vx⟩|miss
  · exact .inl ⟨hit,x,same b x (rc_succ ha ab) (roc_live w ha ab) bn read,vx⟩
  exact .inr miss

/-- Changing the test at a single entry. -/
theorem bqr_keep (same : C d ↔ H' d)
    (read : BFsKeep Q o C F d x) : BFsKeep Q o H' F d x := by
  rcases read with ⟨yes,dx⟩|⟨no,xo⟩
  · exact .inl ⟨same.mp yes,dx⟩
  exact .inr ⟨fun hit => no (same.mpr hit),xo⟩

/-- Remove the auxiliary common multiple from the small-prime part. -/
theorem bqr_inside (w : rw_marked Q e o f M D P)
    (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (orig : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x) :
    BOTotal Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n x := by
  refine bqr_scan w ?_ orig
  intro d y _ _ _ dy
  refine bqr_scan w ?_ dy
  intro a b _ _ _ ab
  exact bqr_keep ⟨fun yes p hp pa => only p hp (yes p hp pa),
    fun yes p hp pa => cover p hp.1 hp.2.1 (yes p hp pa)⟩ ab

/-- Below the returned square the large primes are determined by r. -/
theorem bqr_outside (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dz : Within Q e o d z) :
    BQrOuter Q e o t d ↔ CountPrime Q e o d ∧ ¬ Within Q e o d r := by
  constructor
  · intro hit
    have hp := bqr_prime w hr rr cover hd nd dz hit
    exact ⟨hp,(bqr_test_prime w cover only hp).mp hit⟩
  exact fun hit => (bqr_test_prime w cover only hit.1).mpr hit.2

/-- Apply the same change at every weighted spacing. -/
theorem bqr_weight (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (nz : Within Q e o n z) :
    BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) F) n) o n x ↔
    BOScan Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) F) n) o n x := by
  constructor
  · intro orig
    refine bqr_scan w ?_ orig
    rintro d y hd nd dn ⟨a,b,da,db,ab⟩
    have eq := bqr_outside w hr rr cover only hd nd (within_trans w dn nz)
    exact ⟨a,b,bqr_keep eq da,db,ab⟩
  intro orig
  refine bqr_scan w ?_ orig
  rintro d y hd nd dn ⟨a,b,da,db,ab⟩
  have eq := bqr_outside w hr rr cover only hd nd (within_trans w dn nz)
  exact ⟨a,b,bqr_keep eq.symm da,db,ab⟩

/-- Complementary spacings, including all composite spacings. -/
theorem bqr_rest (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (nz : Within Q e o n z) :
    BOScan Q e o (BFsKeep Q o (fun d => ¬ BQrOuter Q e o t d) F) o n x ↔
    BOScan Q e o (BFsKeep Q o (fun d => ¬ (CountPrime Q e o d ∧ ¬ Within Q e o d r)) F) o n x := by
  constructor
  · intro orig
    refine bqr_scan w ?_ orig
    intro d y hd nd dn dy
    have eq := bqr_outside w hr rr cover only hd nd (within_trans w dn nz)
    exact bqr_keep ⟨fun no hit => no (eq.mpr hit),fun no hit => no (eq.mp hit)⟩ dy
  intro orig
  refine bqr_scan w ?_ orig
  intro d y hd nd dn dy
  have eq := bqr_outside w hr rr cover only hd nd (within_trans w dn nz)
  exact bqr_keep ⟨fun no hit => no (eq.mp hit),fun no hit => no (eq.mpr hit)⟩ dy

#print axioms bqr_scan
#print axioms bqr_keep
#print axioms bqr_inside
#print axioms bqr_outside
#print axioms bqr_weight
#print axioms bqr_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
