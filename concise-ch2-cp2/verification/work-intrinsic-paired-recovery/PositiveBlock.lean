import PositiveBound
import PositiveNodes
import PositiveLarge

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

/-- Combine the opposite skew samples with the opposite unit samples,
    weighting the latter by the norm of the skew coordinate. -/
theorem positive_block {q g : X} (r : ReturnsAt K e f o)
    (em : Plus (Links K) e f e m o)
    (ad : Adjoint (Links K) e f i j) (opp : Plus (Links K) e f i j o)
    (ij : Times (Links K) e f i j c) (ii : K i i a) (ee : K e e d)
    (two : Plus (Links K) e f e e t) (four : Plus (Links K) e f t t l)
    (eight : Plus (Links K) e f l l d)
    (ct : Times (Links K) e f c t x) (tx : Plus (Links K) e f t x z)
    (dd : Times (Links K) e f d d q) (cq : Times (Links K) e f c q g)
    (aa : Plus (Links K) e f a a b) (bg : Plus (Links K) e f b g h) :
    ∃ L, positive_mix K e f L ∧ L o o z ∧ L o e z ∧ L o m z ∧ L e e h := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,v,ie,je,im,jm,ei,ej,vu⟩ := positive_skew_pair r ad opp em ii
  obtain ⟨_,uv⟩ := op.sum_exists p.origin (product_axes vu).2 (product_axes vu).1
  obtain ⟨_,cd⟩ := p.product (product_axis ij) eight.1
  have mean := positive_opposite r ad opp ij ie je two four eight uv ct cd tx
  obtain ⟨A,ma,ao,ae,am,da⟩ := positive_pair_nodes r ie je im jm ei ej vu (comm vu) two uv aa
  obtain ⟨zero,rev,mm⟩ := positive_skew_unit r em ee
  have oo := p.times_zero_left (zero_axis p.origin)
  obtain ⟨B,mb,bo,be,bm,db⟩ := positive_pair_nodes r ee rev zero mm ee zero dd oo two
    (op.plus_zero eight.1 p.origin) (op.plus_zero (product_axis dd) p.origin)
  have sc : SquareValue (Links K) e f c := ⟨_,_,ad,ij⟩
  exact positive_join ma ao ae am da
    (fun P leaf add scale => scale c B sc (mb P leaf add scale))
    ⟨_,bo,ct⟩ ⟨_,be,cd⟩ ⟨_,bm,cd⟩ ⟨_,db,cq⟩ tx mean bg

#print axioms positive_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
