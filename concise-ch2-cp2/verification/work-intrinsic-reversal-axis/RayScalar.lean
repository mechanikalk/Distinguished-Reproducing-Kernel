import PencilTable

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

/-- A single non-origin eigenvector of the intrinsic plane rotation
    forces the multiplier to be one of the two orthogonal outputs. -/
theorem scalar_of_ray (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (turn : Cycle.Plane (Links K) e f o x y) (scale : ProjectiveScale (Links K) e i x y) :
    ∃ j, OrthogonalOutputs K i j := by
  obtain ⟨p,anc,_⟩ := Release.geometry r
  obtain ⟨a,b,c,gx,bc,gy⟩ := turn
  obtain ⟨_,_,ia,ib,gy'⟩ := scaled_axes p gx scale
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gy' (fun _ => Iff.rfl)
  have nb : ¬ Origin (Links K) b := by
    intro zero
    obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single ib (p.times_zero_right scale.1)
    exact nx ((p.axis (zero_axis p.origin) (p.labels gx (p.row_zero (zero_axis p.origin)))).symm ▸ p.origin)
  obtain ⟨d,ii⟩ := p.product scale.1 scale.1
  have db := p.associate ii ib ia
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨t,add⟩ := ops.sum_exists p.origin (.inl rfl) (product_axis ii)
  obtain ⟨_,tb⟩ := p.product add.1 gx.2.1
  obtain rfl := ops.single p.origin (p.right_dist add (p.unit_left gx.2.1) db tb) bc
  obtain rfl := p.cancel_right nb tb (p.times_zero_left gx.2.1)
  obtain ⟨j,adj⟩ := adjoint_exists p scale.1
  exact ⟨j,(output_iff r).mpr ⟨adj,root r adj ((edge_square p anc adj ii).mpr add)⟩⟩

#print axioms scalar_of_ray
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
