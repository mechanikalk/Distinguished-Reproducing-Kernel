import JointDegreeTransfer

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

open ScriptSign

/-- Three tables on one carrier and incidence with the same marks
    and the same linked history. The original table returns. The
    linear table passes only the opposite-shift test. The quadratic
    table passes only the saturation test. -/
theorem joint_degree_independent :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o h : X),
      ReturnsAt K e f o ∧ script_sign_history K ∧ Plus (Links K) e f e e h ∧
      let L := AtIndex (Links K) e f o e
      let R := AtIndex (Links K) e f o h
      OrbitSource L e f o ∧ Equivalent (Links K) (Links L) ∧ script_sign_history L ∧
      OrbitSource R e f o ∧ Equivalent (Links K) (Links R) ∧ script_sign_history R ∧
      (∀ x m, Plus (Links L) e f e m o → Plus (Links L) e f e x m → ¬ L x e e) ∧
      (∀ d, R e e d → ∃ a w t u v, Shell R e f e d a ∧ SquareValue (Links R) e f a ∧
        Temperature.Response R e f e 1 1 w ∧ Times (Links R) e f d w e ∧
        Times (Links R) e f a w t ∧ Projective.metric (Links R) e true o e u v ∧
        NormBelow (Links R) e f t u) ∧
      ¬ ReturnsAt L e f o ∧ ¬ ReturnsAt R e f o := by
  obtain ⟨X,K,e,f,o,law,_,_,_,hist,_⟩ :=
    Concise.FieldModel.ScriptSignExamples.script_sign_model
  have s := law.source
  have p := law.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  obtain ⟨lin,eq,no,opp⟩ := joint_degree_linear s.diagonal.tests
  obtain ⟨quad,eq',no',balance⟩ := joint_degree_quadratic s.diagonal.tests two
  refine ⟨X,K,e,f,o,h,law,hist,two,lin,eq,joint_degree_history s lin eq hist,
    quad,eq',joint_degree_history s quad eq' hist,opp,?_,no,no'⟩
  intro d cell
  exact (joint_degree_balance_iff quad.diagonal d).mp ⟨o,balance d cell⟩

#print axioms joint_degree_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
