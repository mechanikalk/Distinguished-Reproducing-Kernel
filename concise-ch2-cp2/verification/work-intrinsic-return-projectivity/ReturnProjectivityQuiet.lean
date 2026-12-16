import ReturnProjectivityBase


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

/-- Two distinct directions incident with the unit give a live point
    quiet on its entire axis by pulling both points back along one shift. -/
theorem pj_quiet (g : sc_base Q e o) (lb : Q b e) (lu : Q u e) (apart : ¬ Aligned Q b u) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨sym,_,zero,⟨_,_,_,_,_,_,shifts⟩,_⟩ := g
  obtain ⟨_,_,p,ob,_⟩ := shifts b
  obtain ⟨f,fu⟩ := p.onto u
  have ne : ¬ Origin Q e := fun he => he _ (sym _ _ lb)
  have same := (p.compare ne ob fu).mpr (rb_shift_meet sym lb lu)
  refine ⟨f,?_,fun t rt hit => zero t ((same t rt).mpr hit)⟩
  intro hf
  have row : SameRow Q o f :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (hf t h).elim⟩
  exact apart ⟨b,.inl rfl,dc_parallel_row sym p ob fu row⟩

#print axioms pj_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
