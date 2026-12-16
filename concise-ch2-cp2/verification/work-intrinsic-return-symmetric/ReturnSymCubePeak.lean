import ReturnSymCube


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

theorem sy_cube_equal (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b) (xy : Times Q e f x y c)
    (sum : Plus Q e f a b d) (twice : Plus Q e f c c d) : x=y := by
  have op := Seed.moves p.incidence p.moves
  have rx := (product_axes xx).1
  have ry := (product_axes yy).1
  obtain ⟨z,yz⟩ := op.solve p.origin ry rx
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr yz).2.1
  rcases p.split rz with oz|nz
  · exact op.single p.origin yz (op.plus_zero ry oz)
  obtain ⟨u,xz⟩ := p.product rx rz
  obtain ⟨v,yv⟩ := p.product ry rz
  have cu := p.left_dist yz xy xz xx
  have bv := p.left_dist yz yy yv (ab xy)
  obtain ⟨w,ub⟩ := op.sum_exists p.origin (product_axis xz) (product_axis yy)
  obtain ⟨_,cw⟩ := op.sum_exists p.origin (product_axis xy) ub.1
  obtain rfl := p.plus_assoc cu ub sum cw
  obtain rfl := op.cancel p.origin cw twice
  obtain rfl := op.cancel p.origin (op.commute p.origin ub) bv
  exact p.cancel_right nz xz yv

/-- A reversed output pair hitting its first diagonal must coincide.
    Reflect the cubes of the two squared magnitudes. The remaining
    difference of the compact Gram products is the squared difference
    of the scalar labels. -/
theorem sy_cube_peak (r : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (cross : K x y d) (diag : K x x d) : x=y := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨a,xx⟩ := p.product adj.radial adj.radial
  obtain ⟨b,yy⟩ := p.product adj.1 adj.1
  obtain ⟨c,xy⟩ := p.product adj.radial adj.1
  have fa := adj.product p adj xx yy
  have fc := adj.product p (adj.reverse p) xy xy
  obtain ⟨u,eu⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fa.radial
  obtain ⟨v,ev⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fa.1
  obtain ⟨w,ew⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fc.1
  have fu := (adjoint_unit p).add p fa eu ev
  have fw := (adjoint_unit p).add p fc ew ew
  have fd := Cycle.flip r diag diag
  have cu := Range.returned_form r cross ⟨a,line_pair p adj.radial (adj.reverse p) xx,
    (plus _ _ _).mpr eu⟩
  have cw := Range.returned_form r diag ⟨c,line_pair p adj.radial adj xy,(plus _ _ _).mpr ew⟩
  obtain ⟨k,uv⟩ := p.product fu.radial fu.1
  obtain ⟨l,ww⟩ := p.product fw.1 fw.1
  obtain ⟨_,dd⟩ := p.product fd.1 fd.1
  obtain rfl := fixed_cubic p anc ab (fu.product p (fu.reverse p) uv uv)
    (fw.product p fw ww ww) (Range.cube_magnitude p ab cu fu uv fd dd)
    (Range.cube_magnitude p ab cw fw ww fd dd)
  obtain ⟨_,cc⟩ := p.product fc.1 fc.1
  have mul := product_rectangle p ab xx yy xy xy cc
  obtain ⟨i,aa⟩ := op.sum_exists p.origin fa.radial fa.1
  obtain ⟨j,bb⟩ := op.sum_exists p.origin fc.1 fc.1
  obtain ⟨_,ei⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) aa.1
  obtain ⟨_,ej⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) bb.1
  have hi := gap_expand p eu ev uv aa ei mul
  have hj := gap_expand p ew ew ww bb ej cc
  obtain rfl := op.cancel p.origin (op.commute p.origin hi) (op.commute p.origin hj)
  obtain rfl := op.cancel p.origin ei ej
  exact sy_cube_equal p ab xx yy xy aa bb

#print axioms sy_cube_equal
#print axioms sy_cube_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
