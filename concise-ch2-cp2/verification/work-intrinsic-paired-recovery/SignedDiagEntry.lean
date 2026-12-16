import SignedDiagCycle
import SignedDiagSkew
import SignedDiagBatch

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {L : X → X → X → Prop}

/-- No marking occurs on either side of the equivalence. -/
theorem sd_entry_iff (du : Partners K L e f o) :
    sd_reproduce K L ↔ sd_skew_cover K ∧
      ∀ S, Batch S → (∃ x, S x) → (∀ x, S x → Range.Hull K (Growth.Stage K 1) x) →
        ∃ d, Growth.Step K S d ∧ ∀ z, Growth.Step K S z → Range.Precedes K z d := by
  have r := datum_returns_at du.1
  exact (sd_conserve_history du).trans
    ((sd_skew_history r).trans (and_congr Iff.rfl (sd_batch_iff r)))

theorem sd_entry_pair (du : Partners K L e f o) (grow : ∃ x, ordered_grows K x) :
    sd_reproduce K L ↔
      ∀ x y, Range.Hull K (Growth.Stage K 1) x → Range.Hull K (Growth.Stage K 1) y →
        K x y e → ∃ d, Growth.Step K (fun z => z=x ∨ z=y) d ∧
          ∀ z, Growth.Step K (fun z => z=x ∨ z=y) z → Range.Precedes K z d := by
  have r := datum_returns_at du.1
  constructor
  · intro h x y hx hy _
    refine ((sd_entry_iff du).mp h).2 _ (Release.insert y (Release.single x)) ⟨x,.inl rfl⟩ ?_
    rintro z (rfl|rfl)
    · exact hx
    exact hy
  intro h
  exact (sd_conserve_history du).mpr ((script_sign_basis r).mpr ⟨grow,sd_batch_cover r h⟩)

/-- Return and the two-step property can both be recovered after
    recording the selection tests to any finite depth. -/
theorem sd_entry_fold (n : Nat) :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      fold_record K n (contact_least (Links K) K e f o) ∧
      fold_record K n (sd_reproduce K (Dual (Links K) e false)) := by
  constructor
  · intro h
    obtain ⟨l,t⟩ := sd_select_iff.mp h
    exact ⟨fold_write h.1 n _ l,fold_write h.1 n _ t⟩
  exact fun h => sd_select_iff.mpr ⟨fold_read n _ h.1,fold_read n _ h.2⟩

/-- Both incidence inputs and the recording rule occur in the output. -/
theorem sd_entry_record (st : Start Q e f o) (test : sd_probe_repeat Q e) :
    let A := Dual Q e true
    let B := Dual Q e false
    ∀ n, fold_record A n (Start Q e f o) ∧ fold_record A n (sd_probe_repeat Q e) ∧
      fold_record A n (sd_reproduce A B) ∧ fold_record A n (contact_least Q A e f o) ∧
      fold_record A n (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P) := by
  obtain ⟨_,_,r,_,rep,least,_⟩ := sd_raw_build st test
  exact fun n => ⟨fold_write r n _ st,fold_write r n _ test,fold_write r n _ rep,
    fold_write r n _ least,(fold_rules r n).1⟩

/-- An inhabited instance on the constructed model. -/
theorem sd_entry_exists :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      Partners K L e f o ∧ WholeComparison K ∧ Start (Links K) e f o ∧
      sd_probe_repeat (Links K) e ∧ sd_reproduce K L ∧ sd_skew_cover K ∧
      ¬ Repeat.Law K e f o ∧ ∀ n, fold_record K n (sd_reproduce K L) := by
  obtain ⟨X,K,e,f,o,_,_,r,h,miss⟩ := joint_exists
  have du := partner_from_return r
  have test := (sd_conserve_history du).mpr h
  exact ⟨X,K,_,e,f,o,du,datum_full r.datum,dual_tests_start.mp r.source.diagonal.tests,
    (sd_raw_history r (fun _ _ => Iff.rfl)).mpr h,test,((sd_entry_iff du).mp test).1,
    miss,fun n => fold_write r n _ test⟩

/-- A single model separates the joint growth and cycle tests from
    the stronger demand for an attained greatest next reading. -/
theorem sd_entry_miss :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      Partners K L e f o ∧ WholeComparison K ∧ Range.Unique K ∧ Expands K K ∧
      History.Continues K e f o ∧ positive_return K e f ∧
      ordered_grows K e ∧ ordered_cycle K ∧ contact_least (Links K) K e f o ∧
      sd_skew_cover K ∧ (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      ¬ sd_probe_repeat (Links K) e ∧ ¬ sd_reproduce K L ∧
      ¬ (∀ S, Batch S → (∃ x, S x) → (∀ x, S x → Range.Hull K (Growth.Stage K 1) x) →
        ∃ d, Growth.Step K S d ∧ ∀ z, Growth.Step K S z → Range.Precedes K z d) := by
  obtain ⟨X,K,e,f,o,r,w,u,ex,cont,pos,grow,cy,thr,_,_,_,no,_,l,fail,_⟩ := sd_gap_example
  have du := partner_from_return r
  exact ⟨X,K,_,e,f,o,du,w,u,ex,cont,pos,grow,cy,l,(sd_skew_growth r).mpr ⟨e,grow⟩,thr,
    fun h => no ((sd_raw_history r (fun _ _ => Iff.rfl)).mp h),
    fun h => no ((sd_conserve_history du).mp h),fun h => fail ((sd_batch_iff r).mpr h)⟩

#print axioms sd_entry_iff
#print axioms sd_entry_pair
#print axioms sd_entry_fold
#print axioms sd_entry_record
#print axioms sd_entry_exists
#print axioms sd_entry_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
