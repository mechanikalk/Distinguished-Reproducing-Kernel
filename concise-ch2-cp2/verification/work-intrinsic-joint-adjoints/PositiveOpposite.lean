import PositiveFour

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

/-- Cancelling the six copies contributed by a skew pair against
    the eight from the unit diagonal leaves the double. -/
theorem positive_six {q : X} (p : Spine Q e f o)
    (two : Plus Q e f e e t) (three : Plus Q e f t e k)
    (four : Plus Q e f t t l) (eight : Plus Q e f l l d)
    (neg : Plus Q e f q c o) (dbl : Plus Q e f q q w) (triple : Times Q e f k w h)
    (ct : Times Q e f c t x) (cd : Times Q e f c d y) : Plus Q e f h y x := by
  have op := Seed.moves p.incidence p.moves
  have rc := (product_axes ct).1
  have cw := p.left_dist two (p.unit_right rc) (p.unit_right rc) ct
  have oo := op.plus_zero (zero_axis p.origin) p.origin
  have wx := p.plus_medial dbl cw neg neg oo
  obtain ⟨_,cl⟩ := p.product rc four.1
  have xx := p.left_dist four ct ct cl
  have yy := p.left_dist eight cl cl cd
  obtain ⟨_,tw⟩ := p.product two.1 dbl.1
  have ww := p.right_dist two (p.unit_left dbl.1) (p.unit_left dbl.1) tw
  have add := p.right_dist three tw (p.unit_left dbl.1) triple
  have tx := p.plus_medial ww xx wx wx oo
  have ox := op.commute p.origin (op.plus_zero cw.1 p.origin)
  have rest := p.plus_medial (op.plus_zero dbl.1 p.origin) xx wx ox ox
  exact p.plus_medial add yy tx rest ox

theorem positive_opposite (r : ReturnsAt K e f o)
    (ad : Adjoint (Links K) e f i j) (opp : Plus (Links K) e f i j o)
    (ij : Times (Links K) e f i j c) (ie : K i e a) (je : K j e b)
    (two : Plus (Links K) e f e e t) (four : Plus (Links K) e f t t l)
    (eight : Plus (Links K) e f l l d)
    (ab : Plus (Links K) e f a b u)
    (ct : Times (Links K) e f c t x) (cd : Times (Links K) e f c d y)
    (total : Plus (Links K) e f t x z) : Plus (Links K) e f u y z := by
  obtain ⟨p,_,comm,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,three⟩ := op.sum_exists p.origin two.1 (b:=e) (.inl rfl)
  obtain ⟨_,il⟩ := op.sum_exists p.origin ad.radial (b:=e) (.inl rfl)
  obtain ⟨_,jl⟩ := op.sum_exists p.origin ad.1 (b:=e) (.inl rfl)
  have ca := extract_cube p (p.unit_pair ad.radial) il ((ag _ _ _).mp ie)
  have cb := extract_cube p (p.unit_pair ad.1) jl ((ag _ _ _).mp je)
  obtain ⟨_,gap⟩ := op.solve p.origin two.1 ab.1
  obtain ⟨_,_,ii,dbl,tri⟩ := positive_sample_difference p comm opp il jl ca cb ab two three gap
  have neg := p.left_dist opp ii ij (p.times_zero_right ad.radial)
  have plus := positive_six p two three four eight neg dbl tri ct cd
  obtain ⟨_,uy⟩ := op.sum_exists p.origin ab.1 (product_axis cd)
  exact p.plus_assoc gap plus uy total ▸ uy

#print axioms positive_six
#print axioms positive_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
