import ReturnCalSolution
import ReturnCalModels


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

/-- Reading the origin spread computes the reciprocal diagonal height. -/
theorem fr_base (r : ReturnsAt K e f o)
    (h : Projective.form (Links K) e true x x a) :
    ReadS K o x u ↔ Times (Links K) e f a u e := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  exact ((read_both p anc ab true ag).2 _ _ _).trans (base_spread p anc h)

/-- Invert both legs of a factorization by the same spread. -/
theorem fr_height (r : ReturnsAt K e f o)
    (hy : Projective.form (Links K) e true y y b)
    (hx : Projective.form (Links K) e true x x a)
    (oy : ReadS K o y u) (ox : ReadS K o x v)
    (uu : Times (Links K) e f u u v) : Times (Links K) e f b b a := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have bu := (fr_base r hy).mp oy
  have av := (fr_base r hx).mp ox
  have nv := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr av) p.unit).2
  obtain ⟨_,bb⟩ := p.product (product_axes bu).1 (product_axes bu).1
  have bv := product_rectangle p ab bb uu bu bu (p.unit_left (.inl rfl))
  exact p.cancel_right nv bv av ▸ bb

#print axioms fr_base
#print axioms fr_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
