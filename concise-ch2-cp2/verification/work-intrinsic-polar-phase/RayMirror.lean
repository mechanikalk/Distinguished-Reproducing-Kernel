import RaySplit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- The self-adjoint exchange interchanges the two lines. -/
theorem exchange_line (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
    (scale : ProjectiveScale (Links K) e a u x) (swap : Cycle.Exchange (Links K) e f x y) :
    ∃ b, ProjectiveScale (Links K) e b v y := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨adj,mul,_⟩ := (output_iff r).mp h
  obtain ⟨_,b,ae,aj,gx⟩ := scaled_axes p gu scale
  obtain rfl := p.incidence.rays.single ae (p.unit_right scale.1)
  have bi := p.associate aj (ab mul) (p.unit_right scale.1)
  exact ⟨b,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨gx.2.1,_,_,_,_,gv,p.unit_right gx.2.1,bi,exchange_coords p swap gx⟩⟩

theorem eigen_perp (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (t : Cycle.Plane (Links K) e f o x y) (sc : ProjectiveScale (Links K) e i x y)
    (s : Cycle.Exchange (Links K) e f x z) :
    Projective.pairing (Links K) e x z o ∧ Projective.pairing (Links K) e y z o := by
  have p := r.spine
  obtain ⟨j,h⟩ := scalar_of_ray r nx t sc
  have adj := ((output_iff r).mp h).1
  obtain ⟨u,gu⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) adj.1
  obtain ⟨v,gv⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) adj.radial
  obtain ⟨_,sx⟩ := (ray_line r h gu x).mp ⟨y,t,sc⟩
  obtain ⟨_,sz⟩ := exchange_line r h gu gv sx s
  have left := ray_orthogonal r h gu gv sx sz
  exact ⟨left,scale_pairing_left p sc left (p.times_zero_right sc.1)⟩

#print axioms exchange_line
#print axioms eigen_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
