import ReturnBasisActive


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

/-- A loop at the reference would put a loop in every radial set.
    The proof uses just symmetry and incidence-preserving turns.
    It does not decide equality or the existence of loops. -/
theorem rb_cover (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (loop : Q e e) : ∀ x, ∃ u, Radial Q x u ∧ Q u u := by
  intro x
  obtain ⟨y,D,d,xy,⟨a,ra,row⟩⟩ := turn x
  rcases ra with rfl|dis
  · exact ⟨x,.inl rfl,(d.2.2.1 xy xy).mpr ((row _).mp (sym _ _ ((row _).mp loop)))⟩
  obtain ⟨u,ue⟩ := d.2.1 e
  refine ⟨u,.inr ?_,(d.2.2.1 ue ue).mpr loop⟩
  rintro ⟨z,xz,uz⟩
  obtain ⟨v,zv⟩ := d.1 z
  exact dis ⟨v,(d.2.2.1 ue zv).mp uz,(row _).mpr ((d.2.2.1 xy zv).mp xz)⟩

/-- Even the negated cover does not need to exhibit a line. -/
theorem rb_zero_of_gap (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) : Origin Q o := by
  apply rb_origin h.1 _ h.2.1 h.2.2.1 (rb_selected h)
  intro loop
  apply gap
  apply rb_cover h.1 _ loop
  intro x
  obtain ⟨y,D,d,xy,a,_⟩ := h.2.2.2 x
  exact ⟨y,D,d,xy,a⟩

#print axioms rb_cover
#print axioms rb_zero_of_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
