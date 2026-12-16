import PositiveSampleMove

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
open Release RayCycle RowsTurn PolarCode Ordered
open NativeIncidencePlane (Power)

/-- If y is opposite to x, the second difference of the two
    shifted cubes is three times the double of x squared. -/
theorem positive_sample_difference (p : Spine Q e f o) (comm : Abelian Q e f)
    (opp : Plus Q e f x y o) (xu : Plus Q e f x e u) (yv : Plus Q e f y e v)
    (ua : Cube Q e u a) (vb : Cube Q e v b)
    (ab : Plus Q e f a b d) (two : Plus Q e f e e t) (three : Plus Q e f t e k)
    (diff : Plus Q e f t h d) :
    ∃ q w, Times Q e f x x q ∧ Plus Q e f q q w ∧ Times Q e f k w h := by
  have op := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr xu).1
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr yv).1
  obtain ⟨q,xx⟩ := p.product rx rx
  obtain ⟨_,yy⟩ := p.product ry ry
  obtain rfl := (ordered_heat_square_sign p comm xx yy).mpr (.inr opp)
  have rq := product_axis xx
  obtain ⟨_,qx⟩ := p.product rq rx
  obtain ⟨_,qy⟩ := p.product rq ry
  obtain ⟨_,l⟩ := op.sum_exists p.origin (product_axis qx) (b:=e) (.inl rfl)
  obtain ⟨_,r⟩ := op.sum_exists p.origin (product_axis qy) (b:=e) (.inl rfl)
  have bases := p.plus_medial l r (p.left_dist opp qx qy (p.times_zero_right rq)) two
    (op.commute p.origin (op.plus_zero two.1 p.origin))
  obtain ⟨w,dbl⟩ := op.sum_exists p.origin rq rq
  obtain ⟨_,xl⟩ := p.product rx xu.1
  obtain ⟨_,yr⟩ := p.product ry yv.1
  have products := p.plus_medial (p.left_dist xu xx (p.unit_right rx) xl)
    (p.left_dist yv yy (p.unit_right ry) yr) dbl opp (op.plus_zero dbl.1 p.origin)
  obtain ⟨_,tl⟩ := p.product three.1 (product_axis xl)
  obtain ⟨_,tr⟩ := p.product three.1 (product_axis yr)
  obtain ⟨_,tw⟩ := p.product three.1 dbl.1
  have left := cube_plus_unit p two three xu xl
    ⟨_,(mul _ _ _).mpr xx,(mul _ _ _).mpr qx⟩ ua l tl
  have right := cube_plus_unit p two three yv yr
    ⟨_,(mul _ _ _).mpr yy,(mul _ _ _).mpr qy⟩ vb r tr
  have total := p.plus_medial bases (p.left_dist products tl tr tw) left right ab
  exact ⟨_,_,xx,dbl,op.cancel p.origin total diff ▸ tw⟩

/-- On a fixed label this difference is a norm, vanishing only
    when the label vanishes. -/
theorem positive_sample_norm (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (fixed : Adjoint Q e f x x) (opp : Plus Q e f x y o)
    (xu : Plus Q e f x e u) (yv : Plus Q e f y e v)
    (ua : Cube Q e u a) (vb : Cube Q e v b)
    (ab : Plus Q e f a b d) (two : Plus Q e f e e t) (diff : Plus Q e f t h d) :
    SquareValue Q e f h ∧ (h=o → x=o) := by
  obtain ⟨_,three⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin two.1 (b:=e) (.inl rfl)
  obtain ⟨_,_,xx,dbl,tw⟩ := positive_sample_difference p comm opp xu yv ua vb ab two three diff
  have sq : SquareValue Q e f _ := ⟨_,_,fixed,xx⟩
  have st := square_sum p anc (unit_square p) (unit_square p) two
  have sk := square_sum p anc st (unit_square p) three
  refine ⟨square_product p (unit_central comm) sk (square_sum p anc sq sq dbl) tw,?_⟩
  intro zero
  have nk := norm_sum_live p st (unit_square p)
    (norm_sum_live p (unit_square p) (unit_square p) p.unit two) three
  have wz := p.cancel_right nk (comm (zero ▸ tw)) (p.times_zero_left three.1)
  exact p.pin (anisotropic p fixed fixed xx xx dbl (wz.symm ▸ p.origin)).1

#print axioms positive_sample_difference
#print axioms positive_sample_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
