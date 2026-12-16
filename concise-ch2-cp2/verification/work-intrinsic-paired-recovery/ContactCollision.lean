import JointEntry
import ScriptSignQuadraticMonic
import RayUnit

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle ScriptSign

/-- The history supplies both roots of z²+z+1. Their product is one
    and each is the square of the other, so the cubic identifies a
    non-self-adjoint shifted input with the constant reading. -/
theorem contact_collision_of_history (r : ReturnsAt K e f o) (hist : script_sign_history K) :
    ∃ x, Radial (Links K) e x ∧ K x e e ∧ ¬ Adjoint (Links K) e f x x := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  have joint := (script_sign_history_iff r).mp hist
  obtain ⟨u,v,t,ru,rv,uv,et,prod,roots⟩ := script_sign_quadratic_vieta r joint e e re re
  obtain ⟨i,j,k,uu,eu,ij,ke⟩ := (roots u).mpr (.inl rfl)
  have ju := p.incidence.rays.single eu (p.unit_left ru)
  have kt := op.cancel p.origin (op.commute p.origin ke) et
  have it : Plus (Links K) e f i u t := ju ▸ kt ▸ ij
  have iv := op.cancel p.origin (op.commute p.origin it) uv
  have sq : Times (Links K) e f u u v := iv ▸ uu
  have mul := p.incidence.projective_times p.moves
  have cu : Cube (Links K) e u e := ⟨v,(mul _ _ _).mpr sq,(mul _ _ _).mpr (ab prod)⟩
  obtain ⟨x,shift⟩ := op.solve p.origin re ru
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr shift).2.1
  refine ⟨x,rx,(ag _ _ _).mpr ⟨u,p.unit_form shift,cu⟩,?_⟩
  intro fixed
  have same := self_cube_one p anc ab ((adjoint_unit p).add p fixed shift shift) cu
  have ve := p.incidence.rays.single (same ▸ sq : Times (Links K) e f e e v) (p.unit_left re)
  rw [same,ve] at uv
  exact norm_sum_live p (unit_square p) (square_sum p anc (unit_square p) (unit_square p) uv)
    p.unit et p.origin

#print axioms contact_collision_of_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
