import IntrinsicRowsNames
import IntrinsicRowsAngular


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

/-- Only occupied codes. No representative of a row is chosen. -/
def ir_space (Q D : X → X → Prop) (e : X) :=
  {p : X × X // ∃ x, ir_coord Q D e x p}

def ir_graph (Q D : X → X → Prop) (e : X) (p q : ir_space Q D e) :=
  ∃ x y, ir_coord Q D e x p.val ∧ ir_coord Q D e y q.val ∧ Q x y

theorem ir_bridge (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    Bridge Q (ir_graph Q D e) (fun x p => ir_coord Q D e x p.val) := by
  constructor
  · intro x
    obtain ⟨p,h⟩ := cov x
    exact ⟨⟨p,x,h⟩,h⟩
  · exact fun p => p.property
  intro x y p q xp yq
  constructor
  · exact fun h => ⟨x,y,xp,yq,h⟩
  rintro ⟨u,v,up,vq,uv⟩
  have ux := (eq _ _ _ _ up xp).mpr rfl
  have vy := (eq _ _ _ _ vq yq).mpr rfl
  exact sym _ _ ((vy x).mp (sym _ _ ((ux v).mp uv)))

theorem ir_unique (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    ∀ p q, SameRow (ir_graph Q D e) p q → p=q := by
  have d := ir_bridge sym cov eq
  intro p q row
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yq⟩ := d.right q
  have pq : p.val=q.val := (eq _ _ _ _ xp yq).mp ((ir_push_row d xp yq).mpr row)
  cases p
  cases q
  cases pq
  rfl

#print axioms ir_space
#print axioms ir_graph
#print axioms ir_bridge
#print axioms ir_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
