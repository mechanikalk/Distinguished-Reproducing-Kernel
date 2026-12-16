import ReturnShiftSelection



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


variable {L A B : X → X → X → Prop}


/-- Replay a single successful clock in every cell, using a product
    at each step. No totality assumption on the old table is used. -/
theorem kp_total {T : X → Prop} (g : Expansion Q K e f o T) (x y : X) :
    ∃ z, K x y z := by
  have p := g.spine
  obtain ⟨h,t,tick,stop,run⟩ := g.path
  obtain ⟨b,rb,xy,_⟩ := form_value p true x y
  let R := fun (_ : X) v => ∃ u, Radial Q e u ∧ PanelTrack Q e f o b h u v
  have lift : R t t := by
    apply run.diagonal R ⟨e,.inl rfl,.start⟩
    rintro _ _ _ _ ⟨i,ri,prev⟩ _ step
    obtain ⟨j,prod⟩ := p.product rb ri
    exact ⟨j,product_axis prod,prev.step (panel_left p prod) step⟩
  obtain ⟨z,_,path⟩ := lift
  exact ⟨z,(g.2.2.2 x y z).mpr ⟨h,t,b,tick,stop,(shift_entry p _ _ _).mpr xy,path⟩⟩

#print axioms kp_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
