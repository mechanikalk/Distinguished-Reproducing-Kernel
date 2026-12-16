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


/-- In an abelian expansion the emitted unit diagonal can replace
    the original stopping predicate. -/
theorem kp_closed {B : X → Prop} (g : Expansion Q K e f o B) (ab : Abelian Q e f) :
    DiagonalClosed Q K e f o :=
  g.rebuild (g.recognized_iff.mpr ab)

/-- A single value at the unit diagonal fixes the common clock.
    At that clock both readings follow the same row factor. -/
theorem kp_single (g : Expansion Q K e f o (K e e)) (ab : Abelian Q e f)
    (one : ∀ t u, K e e t → K e e u → t=u)
    (x y z w : X) (l : K x y z) (r : K x y w) : z=w := by
  have d := kp_closed g ab
  have p := g.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨t,kt,left⟩ := (d.read two x y z).mp l
  obtain ⟨u,ku,right⟩ := (d.read two x y w).mp r
  obtain rfl := one t u kt ku
  obtain ⟨_,_,factor,_⟩ := form_value p true x y
  exact PanelTrack.unique p g.contact ab two
    ((at_factor p g.contact factor h t z).mp left)
    ((at_factor p g.contact factor h t w).mp right)

#print axioms kp_closed
#print axioms kp_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
