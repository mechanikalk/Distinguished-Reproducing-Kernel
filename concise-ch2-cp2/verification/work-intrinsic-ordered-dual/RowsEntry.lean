import RowsOperators
import RowsExamples

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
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
open Release RayCycle RowsTurn

/-- Starting with an arbitrary ternary table, isolate the three
    return tests and the remaining joint phase test. -/
theorem rows_datum :
    ReturnsAt K e f o ∧ CentreRoots K ↔
      let Q := fun a b => K a b o
      let I := Intercept Q e f o
      Spine Q e f o ∧ Expands K (Rebuild Q e f o) ∧
      (∀ y b, Grid Q e f b e y → ∃ u, ∀ x, Q x y → Area Q e f u x e) ∧
      ∃ x y z, x ≠ o ∧
        (∀ a b, Grid Q e f o a b →
          (Q z a ↔ Q x b) ∧ (Q z b ↔ Q x a) ∧ (Q y a ↔ I x b o e e) ∧ (Q y b ↔ Q x a)) ∧
        I x z o e o ∧ I y z o e o := by
  constructor
  · rintro ⟨r,roots⟩
    obtain ⟨p,exp,cols⟩ := rows_local_expansion.mp r
    exact ⟨p,exp,cols,(rows_joint r).mp roots⟩
  rintro ⟨p,exp,cols,joint⟩
  have r := rows_local_expansion.mpr ⟨p,exp,cols⟩
  exact ⟨r,(rows_joint r).mpr joint⟩

/-- The test and the original return survive both reconstructions.
    The record of the test is supplied by its proof. -/
theorem rows_record (r : ReturnsAt K e f o) :
    let T := Rebuild (fun x y => K x y o) e f o
    let U := Rebuild (fun x y => T x y o) e f o
    let P := ReturnsAt K e f o ∧ ReturnsAt T e f o ∧ ReturnsAt U e f o ∧
      Agree K T ∧ Agree T U ∧ IntrinsicChart U e f o ∧ PointLogic U
    P ∧ Range.Early K P ∧ Range.Early T P ∧ Range.Early U P ∧
      (Range.Early U (CentreRoots K) ↔ CentreRoots K) := by
  intro T U P
  obtain ⟨s,_,_,_,ag,again,_⟩ := rows_fold r
  obtain ⟨v,_,chart,logic,_⟩ := rows_fold s
  have witness : P := ⟨r,s,v,ag,again,chart,logic⟩
  exact ⟨witness,(Range.early_iff r P).mpr witness,(Range.early_iff s P).mpr witness,
    (Range.early_iff v P).mpr witness,Range.early_iff v _⟩

#print axioms rows_datum
#print axioms rows_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
