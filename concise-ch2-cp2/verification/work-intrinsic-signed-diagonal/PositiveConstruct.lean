import PositiveBlock
import PositiveDilute

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

/-- No prescribed phases or coefficients. From a single asymmetric
    comparison we construct a common positive mixture of five samples. -/
theorem positive_construct (r : ReturnsAt K e f o)
    (asym : ∃ x y u v, K x y u ∧ K y x v ∧ u≠v) : positive_four K e f o := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,em⟩ := op.solve p.origin (a:=e) (.inl rfl) (zero_axis p.origin)
  obtain ⟨i,j,c,_,ad,opp,ij,sl,el⟩ := positive_large r asym
  obtain ⟨_,_,_,two,four,eight,_,ee,_⟩ := Temperature.first r
  obtain ⟨_,_,ii,_,ra,_⟩ := rises r i
  have rc := product_axis ij
  have sc : SquareValue (Links K) e f c := ⟨_,_,ad,ij⟩
  obtain ⟨_,ct⟩ := p.product rc two.1
  obtain ⟨_,tx⟩ := op.sum_exists p.origin two.1 (product_axis ct)
  obtain ⟨_,dd⟩ := p.product eight.1 eight.1
  obtain ⟨_,cq⟩ := p.product rc (product_axis dd)
  obtain ⟨_,aa⟩ := op.sum_exists p.origin ra ra
  obtain ⟨_,bg⟩ := op.sum_exists p.origin aa.1 (product_axis cq)
  obtain ⟨_,zd⟩ := p.product tx.1 eight.1
  have da := positive_large_diag r ad ij sl el ee ii
  have le := positive_bound p anc comm two four eight sc da ct tx dd cq aa bg zd
  obtain ⟨_,mix,oo,oe,om,diag⟩ := positive_block r em ad opp ij ii ee two four eight ct tx dd cq aa bg
  have st := square_sum p anc (unit_square p) (unit_square p) two
  have sx := square_product p (unit_central comm) sc st ct
  have nt := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  exact positive_dilute r em ee mix oo oe om diag (square_sum p anc st sx tx)
    (norm_sum_live p st sx nt tx) zd le

theorem positive_four_iff (r : ReturnsAt K e f o) :
    positive_four K e f o ↔ ∃ x y u v, K x y u ∧ K y x v ∧ u≠v :=
  ⟨positive_asymmetric r,positive_construct r⟩

#print axioms positive_construct
#print axioms positive_four_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
