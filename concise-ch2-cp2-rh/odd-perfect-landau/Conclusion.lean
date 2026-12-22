import Completion
import LaterReturns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {K L : X → X → X → Prop}

/-- A scan exists at every positive endpoint. Its consequences for an odd
    endpoint with doubled return are necessary conditions. -/
def DivisorRows (Q : X → X → Prop) (e o d l : X) : Prop :=
  (∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
    ∃ c s, DivisorRead Q e o n c s ∧ rc_count Q e o c ∧ rc_count Q e o s ∧
      ∀ m k v, SameRow Q n m → DivisorRead Q e o m k v → SameRow Q c k ∧ SameRow Q s v) ∧
  (∀ n c s m k v, DivisorRead Q e o n c s → DivisorRead Q e o m k v → SameRow Q n m →
    SameRow Q c k ∧ SameRow Q s v) ∧
  (∀ n c s, (¬ CountDvd Q e o d n) → DivisorRead Q e o n c s → IntrinsicSum Q n n s →
    CountEven Q e o c ∧ ¬ CountPrime Q e o n) ∧
  (∀ n c s, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s →
    (∃ p k a m y h b j u r v, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
      (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
      TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
      DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
      rc_count Q e o r ∧ rc_count Q e o v ∧ am_mul Q e o d r b ∧
      am_mul Q e o a v u ∧ am_mul Q e o r v m ∧
      ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q q p))) ∧
  (∀ p k a m n h b j u c s r, CountPrime Q e o p → rpow_at Q e o p k a → am_mul Q e o a m n →
    (¬ CountDvd Q e o p m) → DivisorRead Q e o a h b → DivisorRead Q e o m j u →
    DivisorRead Q e o n c s → rc_count Q e o r → am_mul Q e o d r b →
    (IntrinsicSum Q n n s ↔
      ∃ v, rc_count Q e o v ∧ am_mul Q e o a v u ∧ am_mul Q e o r v m)) ∧
  (∀ m j u z, DivisorRead Q e o m j u → IntrinsicSum Q m m z →
    ∃ v a n, CountGCD Q e o z u v ∧ rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
      am_mul Q e o a v u ∧ am_mul Q e o a m n ∧
      ∀ w' b r, CountGCD Q e o z u w' → rc_count Q e o b →
        am_mul Q e o b w' u → am_mul Q e o b m r →
        SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n) ∧
  (∀ p k a m j u n c s z, CountPrime Q e o p → rpow_at Q e o p k a → DivisorRead Q e o m j u →
    am_mul Q e o a m n → DivisorRead Q e o n c s → IntrinsicSum Q m m z →
    (¬ CountDvd Q e o p z) →
    (IntrinsicSum Q n n s ↔
      ∃ v g x, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧
        rc_count Q e o g ∧ IntrinsicSum Q u g z ∧ am_mul Q e o p g x ∧
        IntrinsicSum Q x v z))

/-- Two orders at one endpoint. Both the two-step and repeated three-step
    readings occur above each bound. -/
def PathReadings (Q : X → X → Prop) (e o i : X) : Prop :=
  (∀ p q g h b v c s, CountPrime Q e o p → CountPrime Q e o q → (¬ SameRow Q p q) →
    PrimeEquation Q e o i g → PrimeEquation Q e o i h → NormAt Q e o g p → NormAt Q e o h q →
    am_mul Q e o g h b → NormAt Q e o b v → DivisorRead Q e o v c s →
    ∃ t, PairTrace Q e o p q o t ∧ IntrinsicSum Q v e t ∧
      (∃ x j, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j) ∧
      (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k) ∧
      ∀ x j y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k →
        (¬ SameRow Q x y) ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
  (∀ p q g h a b r v c s, CountPrime Q e o p → CountPrime Q e o q → (¬ SameRow Q p q) →
    PrimeEquation Q e o i g → PrimeEquation Q e o i h → NormAt Q e o g p → NormAt Q e o h q →
    am_mul Q e o g g a → am_mul Q e o a h b → am_mul Q e o p p r → am_mul Q e o r q v →
    DivisorRead Q e o v c s →
    ∃ t, IntrinsicSum Q v e t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b p p q t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g h g b p q p t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b q p p t ∧
      ∀ x j y k,
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j →
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k →
        ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
  (∀ m, rc_count Q e o m →
    ∃ x a b z p q g h j k u n r v, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
      am_mul Q e o g h k ∧ am_mul Q e o g g j ∧ am_mul Q e o j h u ∧
      am_mul Q e o p q n ∧ am_mul Q e o p p r ∧ am_mul Q e o r q v ∧
      NormAt Q e o k n ∧ NormAt Q e o u v ∧ Divides Q e o i u z ∧
      (∃ c s t X₁ J₁ Y₁ K₁ A B C, DivisorRead Q e o n c s ∧
        PairTrace Q e o p q o t ∧ IntrinsicSum Q n e t ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g k X₁ J₁ ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h k Y₁ K₁ ∧
        am_mul Q e o k X₁ A ∧ am_mul Q e o k Y₁ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
      ∃ c s t X₂ J₂ Y₂ K₂ A B C, DivisorRead Q e o v c s ∧
        TripleTrace Q e o p p q o t ∧ IntrinsicSum Q v e t ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h u X₂ J₂ ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g u Y₂ K₂ ∧
        am_mul Q e o u X₂ A ∧ am_mul Q e o u Y₂ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C)

/-- Return along the same motion, the first image containing it and the
    test for that image to be the entire return. -/
def ColumnReadings (Q : X → X → Prop) (e o d i : X) : Prop :=
  (∀ x, rc_count Q e o x →
    ∃ n, OPColumnReturn Q e i x n ∧ ∀ p, OPColumnReturn Q e i x p → SameRow Q n p) ∧
  (∀ x a n, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e n →
    (∀ p, OPColumnReturn Q e i x p ↔ SameRow Q n p)) ∧
  (∀ x a b z, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e b →
    IntrinsicSum Q x i z →
    (Gaussian Q e o i z ∧ NormAt Q e o z b ∧
      (CountPrime Q e o b ↔ PrimeEquation Q e o i z))) ∧
  (∀ x a b z, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e b →
    IntrinsicSum Q x i z →
    ((∀ d, rc_count Q e o d →
      (∃ g, CommonGenerator Q e o i d z g) ∧
      (∀ g, CommonGenerator Q e o i d z g → (CountDvd Q e o d b ↔ NormAt Q e o g d)) ∧
      (CountDvd Q e o d b ↔ ∃ g, Gaussian Q e o i g ∧ Divides Q e o i g z ∧ NormAt Q e o g d)) ∧
    ∀ p q n m, Gaussian Q e o i p → Gaussian Q e o i q →
      Divides Q e o i p z → Divides Q e o i q z → NormAt Q e o p n → NormAt Q e o q m →
      (CountDvd Q e o n m ↔ Divides Q e o i p q))) ∧
  (∀ x a n p, rc_count Q e o x → CountDvd Q e o d x → am_mul Q e o x x a →
    IntrinsicSum Q a e n →
    (OPFirstRow Q e o i x p ↔ CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p n)) ∧
  (∀ j x p q, Turn Q e o j → rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
    OPFirstRow Q e o i x p → OPFirstRow Q e o j x q → SameRow Q p q) ∧
  (∀ x a n p, rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e n →
    OPFirstRow Q e o i x p → (OPColumnReturn Q e i x p ↔ CountCover Q e o n)) ∧
  (∀ x z t p, rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
    IntrinsicSum Q x i z → am_star Q e o z t → OPFirstRow Q e o i x p →
    (OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t)) ∧
  (∀ t x z p, Aligned Q e t → rc_count Q e o x → (¬ SameRow Q x o) → CountEven Q e o x →
    IntrinsicSum Q x i z → OPFirstRow Q e o i x p →
    (OPColumnReturn Q e i x p ↔
      ∀ g h u y j v k, Divides Q e o i u z →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k →
        SameRow Q y v))

/-- The first encounter occurs beyond every bound, even if one requires
    the mark to differ from the return. -/
def FirstImages (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ m, rc_count Q e o m →
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧ ∀ i, Turn Q e o i → OPFirstRow Q e o i x p) ∧
  (∀ m, rc_count Q e o m →
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧
      ∀ i, Turn Q e o i → OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p)

/-- The least later shared prime contact exists before the prime test. -/
def LaterImages (Q : X → X → Prop) (e o d : X) : Prop :=
  (∀ y c n, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y → am_mul Q e o y y c →
    IntrinsicSum Q c e n → ∃ x, OPAheadNext Q e o d y n x) ∧
  (∀ y n x z, OPAheadNext Q e o d y n x → OPAheadNext Q e o d y n z → SameRow Q x z) ∧
  (∀ y c n v x, rc_count Q e o y → (¬ SameRow Q y o) → CountDvd Q e o d y →
    am_mul Q e o y y c → IntrinsicSum Q c e n → am_mul Q e o d y v →
    OPAheadNext Q e o d y n x →
    ((CountPrime Q e o n ↔ Smaller Q e o v x) ∧
      ((¬ CountPrime Q e o n) ↔ Within Q e o x v)))

/-- The selected compact and partner tables test the same motion.
    Strict containment is possible even when both tests agree. -/
def PairedReadings (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) : Prop :=
  (∀ x p A B, rc_count Q e o x → rc_count Q e o p → pmv_pair Q A B → A e p →
      (OPCompactMark Q K x p A ↔ OPColumnReturn Q e i x p) ∧
      (OPPartnerMark Q e o L x A ↔ OPColumnReturn Q e i x p)) ∧
  (∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
        pmv_pair Q A B ∧ A e n ∧ OPCompactMark Q K x n A ∧ OPPartnerMark Q e o L x A ∧
        pmv_pair Q C E ∧ C e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
        Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
        (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
        (¬ RowMoved Q (rc_count Q e o) A z) ∧
        ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A))

/-- Three equivalent forms of the unbounded prime norm question.
    Each equivalence leaves the existence question explicit. -/
def PrimeNormTests (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) : Prop :=
  ((∀ m, rc_count Q e o m → ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ ∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n)) ∧
  ((∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ y c r v x, rc_count Q e o y ∧ CountDvd Q e o d y ∧
      Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ am_mul Q e o d y v ∧
      OPAheadNext Q e o d y r x ∧ Smaller Q e o v x)) ∧
  ((∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x p A B, rc_count Q e o x ∧ pmv_pair Q A B ∧ A e p ∧
        OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        ¬ RowMoved Q (rc_count Q e o) A z) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n))

/-- One origin and one pair of tables for every reading. Counts two,
    three and four are successive additions of the selected unit. -/
def InternalReadings (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∃ d t l, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ IntrinsicSum Q t e l ∧
    DivisorRows Q e o d l ∧ FirstImages Q e o ∧ LaterImages Q e o d ∧
    (∃ i, Turn Q e o i) ∧ PrimeNormTests Q e o d K L ∧
    ∀ i, Turn Q e o i →
      PathReadings Q e o i ∧ ColumnReadings Q e o d i ∧
      PairedReadings Q e o i K L

theorem internal_readings (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    InternalReadings Q e o K L := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  refine ⟨d,t,l,two,three,four,?_,?_,?_,turn_exists w,?_,?_⟩
  · exact ⟨fun _ => divisor_read_exists w,
      fun _ _ _ _ _ _ => divisor_read_unique w,
      fun _ _ _ => op_perfect w two,
      fun _ _ _ => op_special w two three four,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => op_exchange w two,
      fun _ _ _ _ => op_reduced w,
      fun _ _ _ _ _ _ _ _ _ _ => op_completion w⟩
  · exact ⟨fun _ => op_first_row_far w,
      fun _ => op_first_row_split w⟩
  · exact ⟨fun _ _ _ => op_ahead_next w two,
      fun _ _ _ _ => op_ahead_unique w,
      fun _ _ _ _ _ => op_ahead_decide w two three⟩
  · obtain ⟨i,hi⟩ := turn_exists w
    exact ⟨op_first_row_return w hi,
      op_ahead_landau w two three,
      op_dual_landau w kr lr hi⟩
  intro i hi
  refine ⟨?_,?_,?_⟩
  · exact ⟨fun _ _ _ _ _ _ _ _ => op_diamond_scan w hi,
      fun _ _ _ _ _ _ _ _ _ _ => op_cube_scan w hi,
      fun _ => op_scans_far w hi⟩
  · exact ⟨fun _ => op_column_exists w hi,
      fun _ _ _ => op_column_return w hi,
      fun _ _ _ _ => op_line w hi,
      fun _ _ _ _ => op_divisors w hi,
      fun _ _ _ _ => op_first_row_test w hi two,
      fun _ _ _ _ => op_first_row_unique w hi,
      fun _ _ _ _ => op_first_row_whole w hi,
      fun _ _ _ _ => op_first_row_faces w hi,
      fun _ _ _ _ => op_first_diamond w hi⟩
  · exact ⟨op_dual_test w kr lr hi,
      op_dual_strict w kr lr hi⟩

/-- The unchanged public input. Selection supplies the unit and the
    frame. Recording is applied only to the proved conclusion. -/
theorem internal_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      InternalReadings Q e o K L ∧ hs_member K L (InternalReadings Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kr,lr⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := internal_readings w kr lr
  exact ⟨o,_,_,ra_origin w,sol,laws,(hs_member_rule sol _).mp laws⟩

/-- Nonvacuity and recovery are downstream of the general proof. -/
theorem internal_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      InternalReadings Q e o K L ∧ hs_member K L (InternalReadings Q e o K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,orig,s,laws,recorded⟩ := (internal_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,orig,s,laws,recorded⟩

#print axioms DivisorRows
#print axioms PathReadings
#print axioms ColumnReadings
#print axioms FirstImages
#print axioms LaterImages
#print axioms PairedReadings
#print axioms PrimeNormTests
#print axioms InternalReadings
#print axioms internal_readings
#print axioms internal_return
#print axioms internal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
