import ReturnFibreProgress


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

/-- If t lies below both squares, then t² lies below their product.
    Reflection of square order yields the mixed bound. -/
theorem ct_mixed (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b) (st : SquareValue Q e f t)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (tu : NormBelow Q e f t u) (tv : NormBelow Q e f t v)
    (prod : Times Q e f a b w) : NormBelow Q e f t w := by
  have cen : NormsCentral Q e f := unit_central ab
  have sw := square_product p cen sa sb prod
  have su := square_product p cen sa sa aa
  have rt := (norm_square_fixed p st).1
  obtain ⟨_,tt⟩ := p.product rt rt
  obtain ⟨_,ut⟩ := p.product (product_axis aa) rt
  obtain ⟨_,uv⟩ := p.product (product_axis aa) (product_axis bb)
  have ww := product_rectangle p ab prod prod aa bb uv
  exact (Range.sq_order p anc ab st sw tt ww).mp (norm_trans p anc
    (norm_mul p cen st tt (ab ut) tu) (norm_mul p cen su ut uv tv))

/-- The average of the readings of a path stays in the overlap
    interval. The gap between its square and the overlap is a represented norm. -/
theorem ct_avg (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) :
    ∃ a u, Plus (Links K) e f a a d ∧ SquareValue (Links K) e f a ∧
      NormBelow (Links K) e f t a ∧ NormBelow (Links K) e f a e ∧
      Times (Links K) e f a a u ∧ NormBelow (Links K) e f t u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have cen : NormsCentral (Links K) e f := unit_central ab
  obtain ⟨v,b,c,xv,oy,yx,bc,sum⟩ := g
  obtain ⟨_,_,only⟩ := fr_read r o x
  have eq := (only v xv).trans (only t ox).symm
  subst v
  obtain ⟨sb,be⟩ := fr_interval r oy
  obtain ⟨sc,ce⟩ := fr_interval r yx
  obtain ⟨nb,nc⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr bc)
    (fr_live r ox)
  obtain ⟨a,h,ah,ch⟩ := nr_midpoint p (product_axes bc).1 (product_axes bc).2
  have dbl := nr_mid_sum p ah ch sum
  have sa := (fr_means p anc ab sb sc nb nc bc sum dbl).1
  have tb := norm_mul p cen sb bc (p.unit_right (product_axes bc).1) ce
  have tc := norm_mul p cen sc (ab bc) (p.unit_right (product_axes bc).2) be
  have ta := (fr_half p anc ab sum dbl (product_axis bc)).2 tb tc
  have ae := (fr_half p anc ab sum dbl (.inl rfl)).1 be ce
  have fh := norm_fixed_gap p (norm_square_fixed p sc) (norm_square_fixed p sa) ch
  obtain ⟨u,aa⟩ := p.product ch.1 ch.1
  obtain ⟨w,hh⟩ := p.product fh.1 fh.1
  exact ⟨a,u,dbl,sa,ta,ae,aa,w,⟨h,h,fh,hh⟩,fr_difference p ab bc ah ch aa hh⟩

#print axioms ct_mixed
#print axioms ct_avg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
