import ScriptSignArrive
import ScriptSignCoverFlag

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open Concise.NativeIncidenceDiagram (GaussianCode PointEncoded NormGraph)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Conjugate)
open Positive Flow


theorem script_sign_all (law : Repeat.Law K e f o) (hx : Adjoint (Links K) e f x x) :
    NormSign (Links K) e f x := by
  have r := ((Repeat.criterion K).mp law).1
  have ft := flag_tests r.source.diagonal.tests
  refine script_sign_reduction law ?_ hx
  intro p P j y U h g hit fixed
  exact script_sign_arrive ft h g hit fixed

/-- All three regions are decided directly from the reproduced scripts.
    This bypasses both a global finite bound and a double negation. -/
theorem script_sign_coverage (law : Repeat.Law K e f o) : UnitCoverage (Links K) := by
  obtain ⟨p,anc,comm,_⟩ := geometry ((Repeat.criterion K).mp law).1
  exact script_sign_to_coverage p anc comm (fun _ => script_sign_all law)

theorem script_sign_norm_root (law : Repeat.Law K e f o) :
    ∀ a, SquareValue (Links K) e f a →
      ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b a := by
  have r := ((Repeat.criterion K).mp law).1
  exact (script_sign_roots r.source.diagonal.tests).mpr
    ⟨ScriptLimit.script_roots law,fun _ => script_sign_all law⟩

theorem script_sign_joint (law : Repeat.Law K e f o) : positive_joint K :=
  (positive_script_iff law).mpr (script_sign_coverage law)

theorem script_sign_expand (law : Repeat.Law K e f o) : positive_expand K e :=
  ((positive_expand_joint ((Repeat.criterion K).mp law).1).mp (script_sign_joint law)).2

theorem script_sign_heat (law : Repeat.Law K e f o) (x : X) :
    ∃ w, Temperature.Response K e f x 3 2 w :=
  ((positive_cycle_iff ((Repeat.criterion K).mp law).1).mp (script_sign_joint law)).2 x

#print axioms script_sign_all
#print axioms script_sign_coverage
#print axioms script_sign_norm_root
#print axioms script_sign_joint
#print axioms script_sign_expand
#print axioms script_sign_heat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
