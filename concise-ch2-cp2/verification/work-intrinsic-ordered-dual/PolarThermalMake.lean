import PolarThermalPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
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
open Release RayCycle RowsTurn Temperature
open NativeIncidencePlane (Power)

theorem polar_thermal_cubed (p : Spine Q e f o) (ab : Abelian Q e f)
    (st : SquareValue Q e f t) (tt : Times Q e f t t a)
    (aa : Times Q e f a a b) (cu : Times Q e f b a c) :
    ∃ w, SquareValue Q e f w ∧ Times Q e f w w c := by
  have sa := square_product p (unit_central ab) st st tt
  obtain ⟨w,at'⟩ := p.product (product_axis tt) (product_axes tt).1
  exact ⟨w,square_product p (unit_central ab) sa st at',product_rectangle p ab at' at' aa tt cu⟩

theorem polar_thermal_make (law : ReturnsAt K e f o)
    (xx : Projective.pairing (Links K) e x x u)
    (add : Plus (Links K) e f e u a) (st : SquareValue (Links K) e f t)
    (tt : Times (Links K) e f t t a) :
    ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨d,_,cell,_⟩ := rises law x
  obtain ⟨_,aa,cu⟩ := Range.returned_form law cell
    (show Projective.form (Links K) e true x x a from
      ⟨u,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,sv,vv⟩ := polar_thermal_cubed p ab st tt ((mul _ _ _).mp aa) ((mul _ _ _).mp cu)
  have rd := product_axis vv
  obtain ⟨_,dd⟩ := p.product rd rd
  obtain ⟨_,dd'⟩ := p.product (product_axis dd) rd
  obtain ⟨q,sq,qq⟩ := polar_thermal_cubed p ab sv vv dd dd'
  have nd := (Temperature.diagonal law cell).2.2
  have nq := (live_factors p ((mul _ _ _).mpr qq)
    (p.product_nonzero (p.product_nonzero nd nd dd) nd dd')).1
  obtain ⟨w,rw,_,qw,_⟩ := p.two_sided_inverse (product_axes qq).1 nq
  obtain ⟨_,ww⟩ := p.product rw rw
  have sw := square_inverse p (unit_central ab) sq qw
  exact ⟨w,sw,d,_,_,cell,⟨_,⟨_,⟨e,⟨rd,rfl⟩,p.unit_left rd⟩,dd⟩,dd'⟩,
    ⟨_,⟨e,⟨rw,rfl⟩,p.unit_left rw⟩,ww⟩,product_rectangle p ab qq ww qw qw (p.unit_left (.inl rfl))⟩

#print axioms polar_thermal_cubed
#print axioms polar_thermal_make
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
