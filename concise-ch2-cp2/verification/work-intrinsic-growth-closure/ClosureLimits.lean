import ClosureThermal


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

/-- A real witness has the thermal responses at every point, including
    nonintegral ones, yet fails the identity-probe condition at every
    live anchor. Ordinary expansion and all singleton extensions hold. -/
theorem cl_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Expands K K ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (∀ h, ¬ Origin (Links K) h → ¬ cl_identity K h) ∧ ¬ cl_full K := by
  obtain ⟨X,K,e,f,o,r,_,ex,_,no⟩ := Concise.FieldModel.PositiveExamples.positive_example_real
  have grows : Expands K K := Release.expands (datum_full r.datum) (fun _ _ _ => Iff.rfl)
  exact ⟨X,K,e,f,o,r,grows,joint_bound_of_return r,
    (positive_ladder_iff r).mp ((positive_expand_iff r).mp ex),cl_single r,
    fun _ nh loop => no ((cl_cycle r nh).mp loop),
    fun full => no ((script_sign_classify r).mp (cl_history r full)).1⟩

/-- Conversely, the product laws, ordinary expansion, the sharp decay
    threshold, and integer responses coexist with failure at the unit
    for every odd numerator and even denominator. -/
theorem cl_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ joint_bound K e f o ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ h, ¬ Origin (Links K) h → cl_identity K h) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧ ¬ cl_full K := by
  obtain ⟨X,K,e,f,o,r,_,_,ex,_,_,_,cyc,dec,_,whole,gap,no,_⟩ :=
    Concise.FieldModel.JointExamples.joint_closure_gap
  exact ⟨X,K,e,f,o,r,ex,joint_bound_of_return r,(ordered_full r).mp ((ordered_cycle_iff r).mp cyc),
    fun _ nh => (cl_cycle r nh).mpr cyc,dec,whole,gap,cl_single r,fun full => no (cl_history r full)⟩

#print axioms cl_real
#print axioms cl_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
