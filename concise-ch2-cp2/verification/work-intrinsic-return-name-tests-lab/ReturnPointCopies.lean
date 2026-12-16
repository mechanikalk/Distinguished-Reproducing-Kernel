import ReturnBareRecovery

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

variable {M N H J : X → X → Prop}

/-- Keep the two marked names and provide two names of each other
    point known to differ from both. No equality decision is made. -/
abbrev pt_names (e o : X) := X ⊕ {z : X // z≠e ∧ z≠o}

def pt_get {e o : X} : pt_names e o → X
  | .inl x => x
  | .inr z => z.val

def pt_pull (e o : X) (Q : X → X → Prop) (x y : pt_names e o) :=
  Q (pt_get x) (pt_get y)

variable {A B C T : pt_names e o}

theorem pt_marks (A : pt_names e o) :
    (pt_get A = e → A = .inl e) ∧ (pt_get A = o → A = .inl o) := by
  cases A with
  | inl x => exact ⟨fun h => congrArg Sum.inl h,fun h => congrArg Sum.inl h⟩
  | inr z => exact ⟨fun h => (z.property.1 h).elim,fun h => (z.property.2 h).elim⟩

theorem pt_bridge (e o : X) (Q : X → X → Prop) :
    Bridge Q (pt_pull e o Q) (fun x y => x = pt_get y) := by
  refine ⟨fun x => ⟨.inl x,rfl⟩,fun y => ⟨pt_get y,rfl⟩,?_⟩
  rintro _ _ _ _ rfl rfl
  exact Iff.rfl

theorem pt_radial (h : Radial (pt_pull e o Q) A B) :
    Radial Q (pt_get A) (pt_get B) := by
  rcases h with eq|off
  · exact .inl (congrArg pt_get eq)
  exact .inr (fun ⟨z,u,v⟩ => off ⟨.inl z,u,v⟩)

theorem pt_original (e o : X) (h : Radial Q a b) :
    Radial (pt_pull e o Q) (.inl a) (.inl b) := by
  rcases h with eq|off
  · exact .inl (congrArg Sum.inl eq)
  exact .inr (fun ⟨z,u,v⟩ => off ⟨pt_get z,u,v⟩)

theorem pt_at_unit (h : Radial Q e (pt_get A)) :
    Radial (pt_pull e o Q) (.inl e) A := by
  rcases h with eq|off
  · exact .inl ((pt_marks A).1 eq.symm).symm
  exact .inr (fun ⟨z,u,v⟩ => off ⟨pt_get z,u,v⟩)

theorem pt_turn (e o : X) (d : Bridge Q Q D) :
    Bridge (pt_pull e o Q) (pt_pull e o Q) (pt_pull e o D) := by
  refine ⟨?_,?_,fun a b => d.edge a b⟩
  · intro x
    obtain ⟨y,h⟩ := d.left (pt_get x)
    exact ⟨.inl y,h⟩
  intro y
  obtain ⟨x,h⟩ := d.right (pt_get y)
  exact ⟨.inl x,h⟩

theorem pt_line (e o : X) (h : LineMotion Q H) :
    LineMotion (pt_pull e o Q) (pt_pull e o H) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,t⟩ := h.1 (pt_get x)
    exact ⟨.inl y,t⟩
  · intro y
    obtain ⟨x,t⟩ := h.2.1 (pt_get y)
    exact ⟨.inl x,t⟩
  intro x y xy k
  have l (z : pt_names e o) : Aligned Q (pt_get k) (pt_get z) ↔ Aligned (pt_pull e o Q) k z :=
    ir_aligned (pt_bridge e o Q) rfl rfl
  exact (l x).symm.trans ((h.2.2 xy _).trans (l y))

theorem pt_pair (e o : X) (p : pmv_pair Q H J) :
    pmv_pair (pt_pull e o Q) (pt_pull e o H) (pt_pull e o J) :=
  ⟨pt_line e o p.1,pt_line e o p.2.1,fun a b => p.2.2 a b⟩

#print axioms pt_names
#print axioms pt_get
#print axioms pt_pull
#print axioms pt_marks
#print axioms pt_bridge
#print axioms pt_radial
#print axioms pt_original
#print axioms pt_at_unit
#print axioms pt_turn
#print axioms pt_line
#print axioms pt_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
