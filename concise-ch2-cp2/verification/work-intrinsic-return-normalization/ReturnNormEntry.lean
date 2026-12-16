import ReturnNormRead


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

/-- The input and its reconstruction rule are recorded at each
    depth. Reading only the two input records proves the reverse
    implication. No record of the conclusion is needed. -/
theorem nr_fold (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (WholeComparison K) ∧ R (nr_test K) ∧
      R (nr_axis_datum (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ nr_test K) ∧
      R (∀ e f o, ReturnsAt K e f o →
        (nr_test K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    obtain ⟨whole,test⟩ := nr_unmarked.mp d
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    obtain ⟨_,e,o,g,c,_⟩ := ir_table_iff.mp d
    have put := fold_write r n
    exact ⟨put _ whole,put _ test,put _ (nr_axis_equiv.mpr ⟨e,o,g,c⟩),
      put _ nr_unmarked,put _ (fun _ _ _ t => nr_growth t),(fold_rules r n).1⟩
  intro h
  exact nr_unmarked.mpr ⟨fold_read n _ h.1,fold_read n _ h.2.1⟩

/-- The main equivalence gives the adaptive readings and a surviving
    incidence edge for one global direction map. The same table
    supplies the entire thermal response and strict finite extensions. -/
theorem nr_joint_solution (whole : WholeComparison K) (test : nr_test K) :
    nr_axis_datum (Links K) ∧
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
    ∃ e f o, ∃ r : ReturnsAt K e f o,
      let p := r.spine
      let U := (polar_code_one (Links K) e,polar_code_zero p)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∃ x y m d, K x y o ∧ Times (Links K) e f x y e ∧
        Plus (Links K) e f m d x ∧ Plus (Links K) e f y d m ∧
        ¬ Origin (Links K) m ∧ nr_meet K e m) ∧
      ∃ D, ordered_products p D ∧
        (∀ v, nr_probe_mixed p (D v) v (D U)) ∧
        ∃ x y a b, Links K x y ∧ ordered_geometry_image p D x a ∧
          ordered_geometry_image p D y b ∧ Links K a b := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  obtain ⟨prod,heat⟩ := nr_expand r test
  obtain ⟨_,a,b,g,c,_⟩ := ir_table_iff.mp (nr_unmarked.mpr ⟨whole,test⟩)
  obtain ⟨D,good⟩ := id prod
  exact ⟨nr_axis_equiv.mpr ⟨a,b,g,c⟩,(nr_growth r).mp test,
    e,f,o,r,heat,(nr_single r).mp prod,D,good,(nr_probe_products r D).mp good⟩

/-- Closed witness with a nonzero midpoint, uniquely oriented phase,
    represented magnitude and simultaneous recovery at every depth. -/
theorem nr_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      WholeComparison K ∧ nr_test K ∧ nr_axis_datum Q ∧
      (∀ n, fold_record K n (nr_test K ∧ nr_axis_datum Q ∧
        (cl_datum K ↔ WholeComparison K ∧ nr_test K) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))) ∧
      ∃ x y m d A i b, K x y o ∧ Times Q e f x y e ∧
        Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧ nr_meet K e m ∧
        ordered_phase r.spine A ∧ A.val i ∧ SquareValue Q e f b ∧
        Times Q e f i b d ∧ ordered_products r.spine (ordered_scale r.spine A) ∧
        ∀ B j a, ordered_phase r.spine B → B.val j → SquareValue Q e f a →
          Times Q e f j a d → polar_code_eq B A ∧ a=b := by
  obtain ⟨X,K,k,_⟩ := cl_exists
  obtain ⟨whole,test⟩ := nr_unmarked.mp k
  obtain ⟨axis,_,e,f,o,r,_,⟨x,y,m,d,hit,inv,mx,ym,nm,meet⟩,_⟩ := nr_joint_solution whole test
  obtain ⟨A,i,b,rest⟩ := nr_products r hit inv mx ym ((nr_meet_iff r).mp meet)
  exact ⟨X,K,e,f,o,r,whole,test,axis,fun n => fold_write r n _
    ⟨test,axis,nr_unmarked,ir_fold (ir_table_iff.mp k).2⟩,x,y,m,d,A,i,b,hit,inv,mx,ym,nm,meet,rest⟩

#print axioms nr_fold
#print axioms nr_joint_solution
#print axioms nr_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
