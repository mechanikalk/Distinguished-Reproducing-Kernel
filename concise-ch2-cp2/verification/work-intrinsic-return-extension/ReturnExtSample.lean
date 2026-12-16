import ReturnExtMeet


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

/-- For each motion find just one live arrow where the paths
    meet. The base point may vary with the motion. -/
def ex_sample (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N →
    ∃ x y U V D z b, ¬ Origin Q x ∧ M x y ∧
      sc_pair Q U V ∧ H D ∧ U x z ∧ V b z ∧ D b y

theorem ex_pick (nx : ¬ Origin Q x) (h : ex_meet Q H) : ex_sample Q H := by
  intro M N m
  obtain ⟨y,xy⟩ := m.1.1 x
  obtain ⟨U,V,D,z,b,g⟩ := h M N m x y xy
  exact ⟨x,y,U,V,D,z,b,nx,xy,g⟩

theorem ex_rows (sym : ∀ x y, Q x y → Q y x) : sc_pair Q (SameRow Q) (SameRow Q) := by
  have line : LineMotion Q (SameRow Q) := by
    refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
    intro x y row k
    constructor
    · rintro ⟨c,h,t⟩
      exact ⟨c,h,fun i => (t i).trans (row i)⟩
    rintro ⟨c,h,t⟩
    exact ⟨c,h,fun i => (t i).trans (row i).symm⟩
  refine ⟨line,line,?_⟩
  intro x y u v a b
  exact (a _).trans ⟨fun h => sym _ _ ((b _).mp (sym _ _ h)),
    fun h => sym _ _ ((b _).mpr (sym _ _ h))⟩

/-- Repeated actions can be extended to include every output name
    representing the same row without changing the step count. -/
theorem ex_pad (sym : ∀ x y, Q x y → Q y x) {C : X → X → Prop}
    (c : sc_pair Q C C) (h : D = Chain C C) :
    sc_pair Q D D ∧ ∃ E, (∃ F, sc_pair Q F F ∧ E = Chain F F) ∧
      ∀ x y z, D x y → SameRow Q y z → E x z := by
  subst D
  have g := sc_join c (ex_rows sym)
  refine ⟨sc_join c c,_,⟨_,g,rfl⟩,?_⟩
  rintro x y z ⟨m,a,b⟩ row
  exact ⟨m,⟨m,a,fun _ => Iff.rfl⟩,y,b,row⟩

#print axioms ex_sample
#print axioms ex_pick
#print axioms ex_rows
#print axioms ex_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
