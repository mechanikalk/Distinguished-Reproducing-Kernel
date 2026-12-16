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

/-- Even without a phase, the reciprocal of two is represented as a
    norm. A point of that norm is strictly inside and away from zero. -/
theorem kc_interior (r : ReturnsAt K e f o) : ∃ x, UnitInterior (Links K) x ∧ x≠o := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have st := square_sum p anc (unit_square p) (unit_square p) two
  have nt := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  obtain ⟨w,rw,nw,tw,_⟩ := p.two_sided_inverse two.1 nt
  have sw := square_inverse p (unit_central ab) st tw
  have half := (p.incidence.projective_plus p.moves _ _ _).mpr
    (p.right_dist two (p.unit_left rw) (p.unit_left rw) tw)
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sw
  exact ⟨x,(unit_interior_iff p anc x).mpr ⟨w,⟨w,xx,half⟩,sw,nw⟩,
    fun eq => (diagonal_live p xx).mpr nw (eq.symm ▸ p.origin)⟩

/-- Taking the intrinsic opposite preserves the open unit ball. -/
theorem kc_inside_neg (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) :
    ∃ a, IntrinsicSum (Links K) x a o ∧ UnitInterior (Links K) a := by
  have g := negate_bridge r.spine
  obtain ⟨a,xa⟩ := g.left x
  exact ⟨a,xa,(dc_interior_map g (fun _ _ => links_swap) xa).mp ix⟩

#print axioms kc_interior
#print axioms kc_inside_neg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
