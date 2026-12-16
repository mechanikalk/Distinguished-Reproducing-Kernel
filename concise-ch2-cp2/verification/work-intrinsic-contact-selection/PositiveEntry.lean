import PositiveExamples
import PositiveCarry
import PositiveCoverage
import PositiveRegion
import PositiveForms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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


/-- Growth and four exact readings jointly test central motion
    with fixed roots and complete classification at the unit. -/
theorem positive_solution (r : ReturnsAt K e f o) :
    (positive_four K e f o ∧ positive_expand K e) ↔
      ((∃ x, ordered_grows K x) ∧ UnitCoverage (Links K)) :=
  (positive_expand_joint r).symm.trans (positive_coverage_iff r)

/-- Choose one marking for the tests. The conclusion applies to
    every admissible marking of the same table. -/
theorem positive_reproduction (law : ReturnsAt K e f o)
    (four : positive_four K e f o) (grow : positive_expand K e)
    {e' f' o' : X} (r : ReturnsAt K e' f' o') :
    let p := r.spine
    let Q := Links K
    let E := polar_code_one Q e'
    let R := polar_code_carrier (Links K) e'
    ∃ a, ordered_phase p a ∧
      let T := ordered_geometry_action p a
      let d := ordered_scale p a
      ordered_products p d ∧ CentralMotion K T ∧ SquaresTo K T (HalfTurn Q) ∧
      (∀ sign, Transport (Dual Q e' sign) T ∧ Transport (Projective.quadrance Q e' sign) T ∧
        Transport (Projective.spread Q e' sign) T) ∧
      ∀ (vs : List (R × R)) (x : R × R × R),
        ordered_eq3 (vs.foldr (fun v => ordered_compact p (d v)) x)
          (ordered_act p (vs.foldr (fun _ => polar_code_mul p a) E)
            (vs.foldr (ordered_boost p) x)) := by
  have joint := (positive_expand_joint law).mpr ⟨four,grow⟩
  exact (ordered_reproduction r).mp (positive_phase r joint)

theorem positive_record (r : ReturnsAt K e f o) :
    Range.Early K (Range.Early K (positive_joint K)) ↔
      VerifiedBit K (positive_four K e f o ∧ positive_expand K e) :=
  (Range.early_iff r _).trans ((Range.early_iff r _).trans
    ((positive_expand_joint r).trans (r.source.verified _).symm))

theorem positive_script_iff (law : Repeat.Law K e f o) :
    positive_joint K ↔ UnitCoverage (Links K) := by
  obtain ⟨i,j,r,roots,outputs,_⟩ := ScriptLimit.script_selection law
  have grow := (ordered_expansion r).mpr ⟨roots,(Cycle.roots r).mp ⟨i,j,outputs⟩⟩
  exact (positive_coverage_iff r).trans ⟨And.right,fun cov => ⟨grow,cov⟩⟩

/-- A supplier from the earlier repeated-script formulation.
    Neither the four cells nor the expansion test is a premise here. -/
theorem positive_script (law : Repeat.Law K e f o) (u : Range.Unique K) :
    positive_joint K ∧ Range.Early K (positive_joint K) ∧
    VerifiedBit K (positive_four K e f o ∧ positive_expand K e) := by
  have joint := (positive_script_iff law).mpr (positive_region_coverage law u)
  have r := ((Repeat.criterion K).mp law).1
  exact ⟨joint,(Range.early_iff r _).mpr joint,
    (r.source.verified _).mpr ((positive_expand_joint r).mp joint)⟩

#print axioms positive_solution
#print axioms positive_reproduction
#print axioms positive_record
#print axioms positive_script_iff
#print axioms positive_script
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
