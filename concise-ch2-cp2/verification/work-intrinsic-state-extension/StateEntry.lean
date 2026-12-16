import StateRank
import StateDirectEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Even the unique nonempty fixed state and arbitrary finite
    retention histories permit the real example, where the incident
    reversal fails for every eligible pair of anchors. -/
theorem st_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) ∧ ¬ st_input K := by
  obtain ⟨X,K,e,f,o,r,_,bound,heat,_,no,gap⟩ := cl_real
  exact ⟨X,K,e,f,o,r,bound,heat,fun _ => st_fixed (datum_full r.datum),
    fun _ n => se_history r n,fun _ _ ny sv fr h =>
      no _ (st_every r ny sv fr).1 ((st_turn_iff r ny sv fr).mp h),
    fun d => gap (cl_exact.mp (st_exact.mp d)).2⟩

/-- Conversely the reversal can succeed at every eligible pair
    and yet the other probes fail to close. -/
theorem st_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ joint_bound K e f o ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v) ∧ ¬ st_input K := by
  obtain ⟨X,K,e,f,o,r,_,bound,_,id,dec,_,fail,_,gap⟩ := cl_skew
  exact ⟨X,K,e,f,o,r,bound,dec,fail,fun _ _ ny sv fr =>
    ⟨(st_turn_iff r ny sv fr).mpr (id _ (st_every r ny sv fr).1),
     fun test => gap ((st_test_iff r ny sv fr).mp test)⟩,
    fun d => gap (cl_exact.mp (st_exact.mp d)).2⟩

/-- Write the tests, the result of selecting the transverse mark,
    the state law, the readback rule and their equivalences back to
    the same table at any finite depth. -/
theorem st_record (n : Nat) :
    let R := fold_record K n
    st_input K ↔ R (st_input K) ∧ R (st_input K ↔ cl_datum K) ∧
      R (∃ e f o, pp_input K e f o) ∧
      R (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      R (∀ y, ∃ x, SameProbes (Links K) y y x y ∧ ¬ SameRow (Links K) x y) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro inp
    have d := st_exact.mp inp
    obtain ⟨_,_,_,r⟩ := comparison_one.mp d.1
    have put := fold_write r n
    exact ⟨put _ inp,put _ st_exact,put _ (cl_unmarked.mp d),
      put _ (fun _ => st_fixed d.1),put _ (st_rank d.1).1,(fold_rules r n).1⟩
  exact fun h => fold_read n _ h.1

/-- A witness in the constructive model. No external field variable
    or choice of an infinite stream occurs in the statement. -/
theorem st_exists :
    ∃ (X : Type) (K : X → X → X → Prop), st_input K ∧
      (∀ n, fold_record K n (st_input K)) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ st_test K y v) ∧
      (∀ S T : X → Prop, Batch S → (∃ x, S x) → Batch T →
        ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ ∀ t, T t → C t) := by
  obtain ⟨X,K,d,_⟩ := cl_exists
  obtain ⟨_,_,_,r⟩ := comparison_one.mp d.1
  have inp := st_exact.mpr d
  refine ⟨X,K,inp,fun n => ((st_record n).mp inp).1,?_,(se_three r).1⟩
  intro y v ny sv fr
  have test := (st_test_iff r ny sv fr).mpr (cl_exact.mp d).2
  exact ⟨((st_thermal r ny sv fr).mp test).1,test⟩

#print axioms st_real
#print axioms st_skew
#print axioms st_record
#print axioms st_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
