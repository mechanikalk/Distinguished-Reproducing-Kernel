import ReturnMidSigns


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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


/-- Whole-graph equivalence under a common change of point names.
    No compatibility with the original incidence is required of D. -/
def mi_same (Q M N : X → X → Prop) :=
  ∃ D, Bridge (ProbeHit Q M) (ProbeHit Q N) D

/-- Among any three symmetric reassignments of the columns along
    their directions, two give equivalent incidence tables. -/
def mi_two (Q : X → X → Prop) :=
  ∀ M N T, sc_pair Q M (Reverse M) → sc_pair Q N (Reverse N) →
    sc_pair Q T (Reverse T) → mi_same Q M N ∨ mi_same Q N T ∨ mi_same Q T M

theorem mi_read (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yz : M y z) :
    ProbeHit Q M x y ↔ Q x z := by
  refine ⟨?_,fun h => ⟨z,yz,h⟩⟩
  rintro ⟨u,yu,h⟩
  exact sym _ _ ((sc_row m yu yz x).mp (sym _ _ h))

theorem mi_self (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (h : mi_swap (Links K) M N) : sc_pair (Links K) M (Reverse M) := by
  refine ⟨m.1,⟨m.1.2.1,m.1.1,fun a b => (m.1.2.2 a b).symm⟩,?_⟩
  intro x y u v xu vy
  obtain ⟨z,yz⟩ := m.2.1.1 y
  have row := mi_inverse r m h vy yz
  exact (m.link xu yz).trans ⟨fun k => links_swap ((row _).mp (links_swap k)),
    fun k => links_swap ((row _).mpr (links_swap k))⟩

theorem mi_symmetry (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    sc_pair Q M (Reverse M) ↔ ∀ x y, ProbeHit Q M x y → ProbeHit Q M y x := by
  constructor
  · rintro k x y ⟨z,yz,h⟩
    obtain ⟨u,xu⟩ := m.1.1 x
    exact ⟨u,xu,sym _ _ ((k.2.2 xu yz).mp h)⟩
  intro h
  refine ⟨m.1,⟨m.1.2.1,m.1.1,fun a b => (m.1.2.2 a b).symm⟩,?_⟩
  intro x y u v xu vy
  exact ⟨fun l => sym _ _ ((mi_read sym m xu).mp (h _ _ ⟨y,vy,l⟩)),
    fun l => (mi_read sym m vy).mp (h _ _ ⟨u,xu,sym _ _ l⟩)⟩

theorem mi_flip (h : mi_same Q M N) : mi_same Q N M := by
  obtain ⟨_,g⟩ := h
  exact ⟨_,g.flip⟩

theorem mi_then (a : mi_same Q M N) (b : mi_same Q N T) : mi_same Q M T := by
  obtain ⟨A,g⟩ := a
  obtain ⟨B,h⟩ := b
  refine ⟨Chain A B,?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := g.left x
    obtain ⟨z,yz⟩ := h.left y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := h.right z
    obtain ⟨x,xy⟩ := g.right y
    exact ⟨x,y,xy,yz⟩
  rintro x y u v ⟨i,xi,iu⟩ ⟨j,yj,jv⟩
  exact (g.edge xi yj).trans (h.edge iu jv)

#print axioms mi_same
#print axioms mi_two
#print axioms mi_read
#print axioms mi_self
#print axioms mi_symmetry
#print axioms mi_flip
#print axioms mi_then
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
