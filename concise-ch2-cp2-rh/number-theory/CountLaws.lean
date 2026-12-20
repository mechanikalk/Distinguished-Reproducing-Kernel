import CountTower
import CountInfinitude
import CountImages
import CountProgression

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The three closures and both routes back to counting at each turn. -/
def CountOrigins (Q : X → X → Prop) (e o : X) : Prop :=
  rc_count Q e o o ∧ rc_count Q e o e ∧ (¬ SameRow Q e o) ∧
  (∀ a, rc_count Q e o a → ∃ x, rc_count Q e o x ∧ IntrinsicSum Q a e x ∧
    (¬ SameRow Q x o) ∧ ∀ b y, IntrinsicSum Q b e y →
      (SameRow Q a b ↔ SameRow Q x y)) ∧
  (∀ x, UnitField Q e o x ↔ ZRational Q e o x) ∧
  (∀ x, UnitField Q e o x → (¬ SameRow Q x o) →
    ∃ y, UnitField Q e o y ∧ am_mul Q e o x y e ∧
      ∀ z, am_mul Q e o x z e → SameRow Q y z) ∧
  (∀ x, UnitSteps Q e o (UnitField Q e o) x ↔ rc_count Q e o x) ∧
  (∃ i, Turn Q e o i) ∧
  ∀ i, Turn Q e o i →
    (∀ j, Turn Q e o j → ∀ x, TurnGrid Q e o i x ↔ TurnGrid Q e o j x) ∧
    (∀ x, TurnGrid Q e o i x ↔ Gaussian Q e o i x) ∧
    (∀ x, UnitField Q e o x ↔ GridRatio Q e o i x ∧ am_star Q e o x x) ∧
    (∀ x, UnitSteps Q e o (fun a => GridRatio Q e o i a ∧ am_star Q e o a a) x ↔
      rc_count Q e o x) ∧
    (∀ x, rc_count Q e o x ↔ TurnGrid Q e o i x ∧ ro_real_square Q e o x) ∧
    (∀ x, Whole Q e o x ↔ TurnGrid Q e o i x ∧ UnitField Q e o x) ∧
    (∃ n, Whole Q e o n ∧ ¬ rc_count Q e o n) ∧
    (∃ h, IntrinsicSum Q h h e ∧ UnitField Q e o h ∧ ¬ TurnGrid Q e o i h) ∧
    TurnGrid Q e o i i ∧ ¬ UnitField Q e o i

theorem count_origins (w : rw_marked Q e o f M D P) : CountOrigins Q e o := by
  refine ⟨rc_null am_refl,count_one w,am_one_live w,?_,fun _ => field_rational w,
    fun _ => field_inverse w,fun _ => field_steps w,turn_exists w,?_⟩
  · intro a ha
    obtain ⟨x,ax⟩ := (an_group w).reversible.toProbeSum.total a e
    refine ⟨x,rc_succ ha ax,ax,roc_live w ha ax,?_⟩
    intro b y by'
    exact ⟨fun r => (an_group w).single ((ag_rows w r am_refl am_refl).mp ax) by',
      rc_injective w ax by'⟩
  intro i hi
  exact ⟨fun _ hj _ => grid_change w hi hj,fun _ => grid_gaussian w hi,
    fun _ => grid_field w hi,fun _ => grid_ratio_steps w hi,fun _ => grid_count w hi,
    fun _ => grid_field_intersection w hi,(grid_strict w hi).1,grid_field_separate w hi⟩

def CountArithmetic (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b, rc_count Q e o a → rc_count Q e o b →
    (∃ c, rc_count Q e o c ∧ IntrinsicSum Q a b c) ∧
    (∃ c, rc_count Q e o c ∧ am_mul Q e o a b c) ∧
    (CountDvd Q e o a b ∨ ¬ CountDvd Q e o a b) ∧
    (CountDvd Q e o a b ↔ Inside (CountDvd Q e o b) (CountDvd Q e o a)) ∧
    (SameRow Q a b ↔ ∀ z, CountDvd Q e o a z ↔ CountDvd Q e o b z) ∧
    ∃ d, CountGCD Q e o a b d ∧
      (∀ c, rc_count Q e o c → CountDvd Q e o c a → CountDvd Q e o c b → CountDvd Q e o c d) ∧
      ∀ c, CountGCD Q e o a b c → SameRow Q d c) ∧
  (∀ d, rc_count Q e o d → (¬ SameRow Q d o) →
    (∀ x, rc_count Q e o x → ∃ q r, CountDivision Q e o d x q r ∧
      ∀ t s, CountDivision Q e o d x t s → SameRow Q q t ∧ SameRow Q r s) ∧
    ∀ x y u v, CongruentCount Q e o d x y → CongruentCount Q e o d u v →
      (∀ a b, IntrinsicSum Q x u a → IntrinsicSum Q y v b → CongruentCount Q e o d a b) ∧
      (∀ a b, am_mul Q e o x u a → am_mul Q e o y v b → CongruentCount Q e o d a b)) ∧
  (∀ p, CountPrime Q e o p ↔ ∃ A B, pmv_pair Q A B ∧ A e p ∧
    ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A)) ∧
  (∀ p, rc_count Q e o p → (¬ SameRow Q p o) → (¬ SameRow Q p e) →
    (CountPrime Q e o p ↔ ∀ x y z, rc_count Q e o x → rc_count Q e o y →
      am_mul Q e o x y z → CountDvd Q e o p z → CountDvd Q e o p x ∨ CountDvd Q e o p y)) ∧
  (∀ x, rc_count Q e o x → (¬ SameRow Q x o) → ∀ S : X → Prop,
    (∀ a, SameRow Q a e → S a) →
    (∀ p a b, CountPrime Q e o p → rc_count Q e o a → (¬ SameRow Q a o) →
      S a → am_mul Q e o p a b → S b) → S x) ∧
  ∀ n, rc_count Q e o n → ∃ p, CountPrime Q e o p ∧ Smaller Q e o n p

theorem count_arithmetic (w : rw_marked Q e o f M D P) : CountArithmetic Q e o := by
  refine ⟨?_,?_,fun _ => count_prime_motion w,fun _ => count_product_iff w,
    fun _ => count_prime_induction w,fun _ => count_primes_unbounded w⟩
  · intro a b ha hb
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    obtain ⟨d,gcd⟩ := count_gcd w ha hb
    exact ⟨⟨c,count_add w ha hb ab,ab⟩,cd_mul w ha hb,cd_decide w ha hb,
      count_image_order w hb,count_image_equal w ha hb,d,gcd,
      fun _ => count_greatest w gcd,fun _ => count_gcd_unique w gcd⟩
  intro d hd nd
  constructor
  · intro x hx
    obtain ⟨q,r,div⟩ := residue_exists w hx hd nd
    exact ⟨q,r,div,fun _ _ => residue_unique w hd div⟩
  intro x y u v xy uv
  exact ⟨fun _ _ => residue_add w hd nd xy uv,fun _ _ => residue_mul w hd nd xy uv⟩

def CountQuadraticLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ i, Turn Q e o i →
    (∀ a b, Gaussian Q e o i a → Gaussian Q e o i b →
      ∃ d, CommonGenerator Q e o i a b d) ∧
    (∀ q, PrimeEquation Q e o i q ↔
      Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
      ∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y → am_mul Q e o x y z →
        Divides Q e o i q z → Divides Q e o i q x ∨ Divides Q e o i q y) ∧
    (∀ p, CountPrime Q e o p →
      (GaussianSplit Q e o i p ↔ SignedSquares Q e o p) ∧
      (PrimeEquation Q e o i p ↔ ¬ SignedSquares Q e o p) ∧
      ∀ z, Gaussian Q e o i z → NormAt Q e o z p → PrimeEquation Q e o i z) ∧
    (∃ n d m x y, IntrinsicSum Q e e n ∧ am_mul Q e o n n d ∧
      IntrinsicSum Q d e m ∧ IntrinsicSum Q e i x ∧ IntrinsicSum Q n i y ∧
      CountPrime Q e o n ∧ CountPrime Q e o m ∧ NormAt Q e o x n ∧ NormAt Q e o y m ∧
      PrimeEquation Q e o i x ∧ PrimeEquation Q e o i y) ∧
    ∃ n m d, IntrinsicSum Q e e n ∧ IntrinsicSum Q n e m ∧ IntrinsicSum Q m e d ∧
      CountPrime Q e o m ∧ PrimeEquation Q e o i m ∧
      (∀ p, CountPrime Q e o p → CongruentCount Q e o d p m → PrimeEquation Q e o i p) ∧
      ∀ p k a, CountPrime Q e o p → rc_count Q e o k → am_mul Q e o d k a →
        IntrinsicSum Q a m p → PrimeEquation Q e o i p

theorem count_quadratic_laws (w : rw_marked Q e o f M D P) : CountQuadraticLaws Q e o := by
  intro i hi
  refine ⟨fun _ _ => row_euclidean_generator w hi,fun _ => row_prime_product_iff w hi,
    fun _ hp => ⟨count_prime_squares w hi hp,count_prime_stays_gaussian w hi hp,
      fun _ => count_prime_norm w hi hp⟩,count_prime_examples w hi,?_⟩
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨n,two⟩ := g.total e e
  obtain ⟨m,three⟩ := g.total n e
  obtain ⟨d,four⟩ := g.total m e
  exact ⟨n,m,d,two,three,four,count_prime_three w two three,gaussian_prime_three w hi two three four,
    fun _ hp => count_prime_three_mod_four w hi hp two three four,
    fun _ _ _ hp => count_prime_four_add_three w hi hp two three four⟩

#print axioms CountOrigins
#print axioms count_origins
#print axioms CountArithmetic
#print axioms count_arithmetic
#print axioms CountQuadraticLaws
#print axioms count_quadratic_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
