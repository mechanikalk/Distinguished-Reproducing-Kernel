import RayBuild

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

/-- The invariant line is the orthogonal complement of the opposite
    normalized point, using the recovered projective pairing. -/
theorem ray_polarity (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v) (x : X) :
    Projective.pairing (Links K) e x u o ↔ ∃ a, ProjectiveScale (Links K) e a v x := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  obtain ⟨ij,mul,add⟩ := (output_iff r).mp h
  have op := Seed.moves p.incidence p.moves
  constructor
  · intro xu
    obtain ⟨a,b,gx⟩ := p.cover x
    obtain ⟨_,bi⟩ := p.product gx.2.1 ij.radial
    obtain ⟨_,sum⟩ := op.sum_exists p.origin gx.1 (product_axis bi)
    obtain rfl := pair_unique p (pair_grid p gx gu (adjoint_unit p) (ij.reverse p)
      (p.unit_right gx.1) bi sum) xu
    obtain ⟨_,ai⟩ := p.product gx.1 ij.radial
    obtain ⟨_,aj⟩ := p.product gx.1 ij.1
    have opp := p.right_dist sum aj (p.associate bi mul (p.unit_right gx.2.1))
      (p.times_zero_left ij.1)
    obtain rfl := op.cancel p.origin opp
      (p.left_dist (op.commute p.origin add) aj ai (p.times_zero_right gx.1))
    exact ⟨_,(p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨gx.1,_,_,_,_,gv,p.unit_right gx.1,ai,gx⟩⟩
  rintro ⟨_,sc⟩
  obtain ⟨_,neg,ii,_⟩ := product_cycle r ij mul add
  have vu := pair_grid p gv gu (adjoint_unit p) (ij.reverse p) (p.unit_right (.inl rfl)) ii neg
  exact scale_pairing_left p sc vu (p.times_zero_right sc.1)

/-- Arbitrary points from the two lines have zero projective pairing. -/
theorem ray_orthogonal (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
    (sx : ProjectiveScale (Links K) e a u x)
    (sy : ProjectiveScale (Links K) e b v y) :
    Projective.pairing (Links K) e x y o := by
  have p := r.spine
  have yu := (ray_polarity r h gu gv y).mpr ⟨b,sy⟩
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain rfl := adjoint_unique p (pair_hermitian p yu uy) (adjoint_zero p)
  exact scale_pairing_left p sx uy (p.times_zero_right sx.1)

#print axioms ray_polarity
#print axioms ray_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
