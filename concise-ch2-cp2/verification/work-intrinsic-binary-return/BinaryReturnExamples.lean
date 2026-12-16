import BinaryReturnDatum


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

/-- Both countermodels satisfy the single step. A failure on one
    realization excludes all choices of the marks on this graph. -/
theorem br_failure (r : ReturnsAt K e f o) (gap : ¬ st_input K) :
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K) :=
  ⟨br_law_of r (fun _ _ => Iff.rfl),rl_once_of r,br_read_of r,
    fun d => gap (st_exact.mpr ((br_all r (fun _ _ => Iff.rfl)).mp d))⟩

theorem br_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1))) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → ¬ st_turn K y v) := by
  obtain ⟨X,K,e,f,o,r,_,heat,_,grow,no,gap⟩ := st_real
  obtain ⟨a,b,c,d⟩ := br_failure r gap
  exact ⟨X,K,e,f,o,a,b,c,d,heat,grow,no⟩

theorem br_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      br_law (Links K) e f o ∧ rl_once (Links K) e o ∧
      Agree K (br_table (Links K) e f o) ∧ ¬ br_datum (Links K) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ y v, ¬ Origin (Links K) y → SameProbes (Links K) y y v y →
        ¬ SameRow (Links K) v y → st_turn K y v ∧ ¬ st_test K y v) := by
  obtain ⟨X,K,e,f,o,r,_,dec,fail,turn,gap⟩ := st_skew
  obtain ⟨a,b,c,d⟩ := br_failure r gap
  exact ⟨X,K,e,f,o,a,b,c,d,dec,fail,turn⟩

#print axioms br_failure
#print axioms br_real
#print axioms br_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
