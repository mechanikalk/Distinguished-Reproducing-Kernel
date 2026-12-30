import BSmDivisors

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

/-- The bound on the prime factors of a spacing is decidable on
    positive count rows and unchanged by row agreement. -/
theorem bsm_test (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    BFsTest Q e o (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) := by
  obtain ⟨t,ht,_,cover,only⟩ := bqr_cover w hr
  have ok := bfs_inside w ht
  constructor
  · intro d hd nd
    rcases ok.1 d hd nd with yes|no
    · exact .inl ((bsm_inner cover only).mp yes)
    exact .inr (fun yes => no ((bsm_inner cover only).mpr yes))
  intro d a hd nd da
  exact (bsm_inner cover only).symm.trans ((ok.2 d a hd nd da).trans (bsm_inner cover only))

/-- Split the next double total by every prime factor of the spacing,
    with the actual signed quotient reading on both sides. -/
theorem bsm_split (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (first : BOScan Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n u)
    (last : BOScan Q e o (BFsKeep Q o
      (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v)
    (full : BOTotal Q e o (BODiv Q e o G) n x) : IntrinsicSum Q u v x := by
  have ok := bsm_test w hr
  have raw := bk_at_data w data hn
  obtain ⟨a,total⟩ := bo_exists w raw (rc_null am_refl) hn
  exact (ag_rows w am_refl am_refl (am_rev (bk_transfer w data hn full total))).mp
    (bk_sum w (bfs_keep w raw (bfs_neg ok)) raw (bfs_add w raw ok) first last total)

/-- Compare the contribution of all the spacings containing a large
    prime with that of the divisor count of those primes. -/
theorem bsm_factor (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (last : BOScan Q e o (BFsKeep Q o
      (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v)
    (raw : BOScan Q e o (BLAt Q e o G
      (BODiv Q e o (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e))) n) o n x) :
    SameRow Q v x := by
  have coeff := bo_repeat_data w (bfs_keep w (ba_ones w) (bqr_test w ht nt))
  have src := bk_at_data w data hn
  refine bo_prefix w am_refl ?_ last raw am_refl
  rintro d a u y hd nd dn da val ⟨b,c,ab,ac,bc⟩
  obtain ⟨l,dl⟩ := coeff.1 d hd nd
  have lb := coeff.2.2 d a l b hd nd da dl ab
  rcases val with ⟨no,du⟩|⟨no,uo⟩
  · have el := bsm_divisors w hr rr ht nt cover hd nd (within_trans w dn nz)
      (.inl ⟨fun hit => no ((bsm_inner cover only).mp hit),am_refl⟩) dl
    exact am_congr w am_one_left bc (am_trans el lb) (src.2.2 d a u c hd nd da du ac)
  have ol := bsm_divisors w hr rr ht nt cover hd nd (within_trans w dn nz)
    (.inr ⟨fun miss => no (fun hit => miss ((bsm_inner cover only).mpr hit)),am_refl⟩) dl
  exact am_trans uo (am_rev ((am_zero w bc).mpr (.inl (am_rev (am_trans ol lb)))))

#print axioms bsm_test
#print axioms bsm_split
#print axioms bsm_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
