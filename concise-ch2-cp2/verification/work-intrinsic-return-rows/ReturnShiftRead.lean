import ReturnCutRecord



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- Read the compact entry at a predecessor, with the origin at a
    missing predecessor. This recovers every cell of the other sign. -/
theorem sh_pre (r : ReturnsAt K e f o) :
    Agree (Predecessor (Links K) e f o K) (Dual (Links K) e false) := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have st : Start (Links K) e f o := start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr ab⟩)
  obtain ⟨test,read⟩ := chart_iff.mpr (direct_dual.mpr ⟨st,ag⟩)
  intro x y z
  exact (predecessor_agree read x y z).trans (chart_partner test x y z)

/-- Reversing the ordered pair gives the adjoint reading. -/
theorem sh_pre_flip (r : ReturnsAt K e f o)
    (xy : Dual (Links K) e false x y u) (yx : Dual (Links K) e false y x v) :
    Adjoint (Links K) e f u v := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  exact nx_reverse p anc ab xy yx

/-- Totality of the recovered table decides whether a predecessor exists,
    including at a pole. -/
theorem sh_pre_total (r : ReturnsAt K e f o) : ∀ x y,
    (∃ a, RowChart (Links K) e f o a y x) ∨ (¬ ∃ a, RowChart (Links K) e f o a y x) := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  intro x y
  obtain ⟨z,_,cell,_⟩ := dual_value p anc ab false x y
  rcases (sh_pre r x y z).mpr cell with ⟨none,_⟩|⟨a,step,_⟩
  · exact .inr none
  exact .inl ⟨a,step⟩

#print axioms sh_pre
#print axioms sh_pre_flip
#print axioms sh_pre_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
