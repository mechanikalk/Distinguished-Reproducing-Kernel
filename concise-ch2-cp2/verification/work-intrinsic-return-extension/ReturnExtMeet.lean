import ReturnMidEntry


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- Starting with any one arrow x → y, two legs U,V must meet.
    The extra motion D takes the second starting point to y.
    Choices may depend on this individual arrow. -/
def ex_meet (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N → ∀ x y, M x y →
    ∃ U V D z b, sc_pair Q U V ∧ H D ∧ U x z ∧ V b z ∧ D b y

/-- The motion that acts on both slots is used once. -/
def ex_once (Q : X → X → Prop) := ex_meet Q (fun D => sc_pair Q D D)

/-- Repeat exactly the same motion on both slots. -/
def ex_twice (Q : X → X → Prop) :=
  ex_meet Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C)

/-- One decomposition works simultaneously on the two legs
    of the whole table, including the literal endpoint names. -/
def ex_whole (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N → ∃ U V D, sc_pair Q U V ∧ H D ∧
    (∀ x y, M x y → ∃ z b, U x z ∧ V b z ∧ D b y) ∧
    (∀ x y, N x y → ∃ z b, V x z ∧ U b z ∧ D b y)

theorem ex_local (h : ex_whole Q H) : ex_meet Q H := by
  intro M N m x y xy
  obtain ⟨U,V,D,w,d,p,_⟩ := h M N m
  obtain ⟨z,b,t⟩ := p x y xy
  exact ⟨U,V,D,z,b,w,d,t⟩

theorem ex_forget (h : ex_twice Q) : ex_once Q := by
  intro M N m x y xy
  obtain ⟨U,V,_,z,b,g,⟨C,c,rfl⟩,t⟩ := h M N m x y xy
  exact ⟨U,V,_,z,b,g,sc_join c c,t⟩

#print axioms ex_meet
#print axioms ex_once
#print axioms ex_twice
#print axioms ex_whole
#print axioms ex_local
#print axioms ex_forget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
