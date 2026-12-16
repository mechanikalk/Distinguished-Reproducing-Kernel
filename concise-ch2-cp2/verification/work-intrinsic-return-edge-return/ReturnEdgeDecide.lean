import ReturnLocalRecord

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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The shift into the reference lets us decide equality at that
    one mark even when other points may have many names. -/
theorem er_decide (g : lm_base Q e o) (x : X) : x=e ∨ x≠e := by
  obtain ⟨M,m⟩ := g.2.2.1
  obtain ⟨w,wx⟩ := m.1.onto x
  rcases lm_quiet_split g w with ow|nw
  · have r : SameRow Q w o := fun k =>
      ⟨fun h => (ow k h).elim,fun h => (g.2.1 k h).elim⟩
    exact .inl (lm_axis_distinct g (.inl rfl) (dc_parallel_row g.1 m.1 wx m.2.1 r))
  right
  intro eq
  subst x
  apply nw
  intro k wk
  have nk : ¬ Origin Q k := fun t => t w (g.1 _ _ wk)
  have wo := (m.1.compare nk wx m.2.1).mpr (fun _ _ => Iff.rfl)
  exact g.2.1 k ((wo k (.inl rfl)).mp wk)

theorem er_separate (g : lm_base Q e o) (h : ∀ k, Q e k → Q z k → z=e) :
    Aligned Q e z := by
  refine ⟨z,?_,fun _ => Iff.rfl⟩
  rcases er_decide g z with eq|ne
  · exact .inl eq.symm
  exact .inr fun ⟨k,ek,zk⟩ => ne (h k ek zk)

#print axioms er_decide
#print axioms er_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
