import ReturnOrbitExample
import ReturnOrbitObstruction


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

/-- The two operators, a unique orientation for every echo motion,
    continued growth and the decay threshold can coexist with a
    particular intermediate point at which observation fails. -/
theorem ro_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ History.Continues K e f o ∧ ordered_grows K e ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ D, ro_sign_motion K L D →
        (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
        ¬ (ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false)) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ ro_diagonal K e ∧ ¬ ro_law (Links K) ∧
      (∀ x d, K x x d → ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=d)) ∧
      ∃ d t M N, K e e d ∧ sc_pair (Links K) M N ∧ M e t ∧ M t d ∧
        ¬ ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) ∧
        ∃ S, ro_blind (Links K) S ∧ S e ∧ S d ∧ ¬ S t := by
  obtain ⟨X,K,e,f,o,r,_,_,ex,cont,_,grow,cyc,dec,_,whole,gap,_,_⟩ :=
    Concise.FieldModel.JointExamples.joint_closure_gap
  have du := nx_partner r
  have miss : ∀ w, ¬ Temperature.Response K e f e 3 2 w := gap 1 1
  have no : ¬ ro_diagonal K e := by
    intro test
    obtain ⟨w,h⟩ := ro_response r test e
    exact miss w h
  exact ⟨X,K,_,e,f,o,r,du,ex,cont,grow,(ordered_cycle_products r).mp cyc,
    fun _ => ro_rigid du grow,dec,whole,miss,no,fun law => no ((ro_joint r).mpr law),
    ro_failure r grow miss⟩

#print axioms ro_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
