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

/-- A square has at most one root among the represented norms.
    This also covers the zero root. -/
theorem ex_positive_unique (r : ReturnsAt K e f o)
    (sa : SquareValue (Links K) e f a) (sb : SquareValue (Links K) e f b)
    (aa : Times (Links K) e f a a x) (bb : Times (Links K) e f b b x) : a=b :=
  ordered_heat_root_unique r.spine (geometry r).2.2.1 sa sb aa bb

/-- The only represented norm which acts as a unitary scalar is the unit. -/
theorem ex_positive_unit (r : ReturnsAt K e f o)
    (pos : SquareValue (Links K) e f a) (unit : UnitFactor (Links K) e f a) : a=e := by
  have p := r.spine
  obtain ⟨v,av,prod⟩ := unit
  have eq := adjoint_unique p av (norm_square_fixed p pos)
  subst v
  have ee : Times (Links K) e f e e e := p.unit_left (.inl rfl)
  exact ex_positive_unique r pos ⟨e,e,adjoint_unit p,ee⟩ prod ee

/-- In a decomposition into a fixed factor and a unitary factor,
    the squared fixed factor is the norm of the product. -/
theorem ex_positive_norm (r : ReturnsAt K e f o)
    (fix : Adjoint (Links K) e f b b) (ud : UnitFactor (Links K) e f d)
    (bd : Times (Links K) e f b d a)
    (ax : Adjoint (Links K) e f a x) (ay : Times (Links K) e f a x y) :
    Times (Links K) e f b b y := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  obtain ⟨u,du,unit⟩ := ud
  obtain ⟨v,bu⟩ := p.product fix.1 du.1
  have eq := adjoint_unique p (fix.product p du bd (comm bu)) ax
  subst v
  obtain ⟨w,bb⟩ := p.product fix.1 fix.1
  have h := product_rectangle p comm bd bu bb unit (p.unit_right (product_axis bb))
  exact p.incidence.rays.single h ay ▸ bb

/-- The represented norm in a polar decomposition is independent of
    the decomposition, even when the original product is zero. -/
theorem ex_positive_fixed (r : ReturnsAt K e f o)
    (sb : SquareValue (Links K) e f b) (sc : SquareValue (Links K) e f c)
    (ud : UnitFactor (Links K) e f d) (uu : UnitFactor (Links K) e f u)
    (bd : Times (Links K) e f b d a) (cu : Times (Links K) e f c u a) : b=c := by
  have p := r.spine
  obtain ⟨x,ax⟩ := adjoint_exists p (product_axis bd)
  obtain ⟨y,ay⟩ := p.product ax.radial ax.1
  exact ex_positive_unique r sb sc
    (ex_positive_norm r (norm_square_fixed p sb) ud bd ax ay)
    (ex_positive_norm r (norm_square_fixed p sc) uu cu ax ay)

#print axioms ex_positive_unique
#print axioms ex_positive_unit
#print axioms ex_positive_norm
#print axioms ex_positive_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
