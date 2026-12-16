import NativeRayJoint
import NativeRayRight
import NativeRayLaw

/-! Directional measurements, side laws and signed arithmetic on every exact return. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def RayGeometry (Q : X → X → Prop) (e o : X) :=
  (∀ x y, (∃ s, RaySpread Q e x y s) ↔ (¬ Origin Q x) ∧ ¬ Origin Q y) ∧
  (∀ x y s t, RayReading Q e x y s t →
    RayReading Q e y x s t ∧ (Origin Q s ↔ Aligned Q y x) ∧ (s=e ↔ Silent Q x y) ∧
    (∀ z, ¬ Origin Q z → Aligned Q x z → RayReading Q e z y s t) ∧
    ∀ u v, RayReading Q e x y u v → s=u ∧ t=v) ∧
  (∀ s t, (∃ x, Projective.metric Q e true o x s t) ↔
    (¬ Origin Q t) ∧ ∃ y, RayReading Q e e y s t) ∧
  (∀ x y, AxisValue Q e (SideQuadrance Q e x y) ∧ ∀ a, SideQuadrance Q e x y a →
    SideQuadrance Q e y x a ∧ (Origin Q a ↔ SameRow Q x y)) ∧
  (∀ x y z, ((∃ s t, VertexReading Q e x y z s t) ↔ ¬ SameRow Q x y ∧ ¬ SameRow Q x z) ∧
    ∀ s t u v, VertexReading Q e x y z s t → VertexReading Q e x y z u v → s=u ∧ t=v) ∧
  (∀ x y z s t u v b d, VertexReading Q e x y z s t → VertexReading Q e y x z u v →
    SideQuadrance Q e x z b → SideQuadrance Q e y z d →
    ∃ h, Projective.times Q e s b h ∧ Projective.times Q e u d h) ∧
  ∀ x y z t a b d, VertexReading Q e x y z e t → SideQuadrance Q e x y a →
    SideQuadrance Q e x z b → SideQuadrance Q e y z d → Projective.plus Q e a b d

theorem ray_geometry (d : DualTests Q e f o) : RayGeometry Q e o := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := dilation_order p a d.2
  refine ⟨ray_domain p,fun _ _ _ _ g => ⟨ray_flip p c g,ray_zero_iff p a c g,
    (ray_perpendicular p g).2,fun _ => ray_change p c g,fun _ _ => ray_single p g⟩,
    ray_compact_iff p a c,fun x y => ⟨side_unique p x y,fun _ h => ⟨(side_reverse p).mp h,
      side_zero p h⟩⟩,fun x y z => ⟨vertex_domain p x y z,fun _ _ _ _ => vertex_single p c⟩,?_,?_⟩
  · intro x y z s t u v b j g h xb yj
    obtain ⟨_,l,r⟩ := vertex_spread_law p c g h xb yj
    have mul := p.incidence.projective_times p.moves
    exact ⟨_,(mul _ _ _).mpr l,(mul _ _ _).mpr r⟩
  exact fun _ _ _ _ _ _ _ g h k l =>
    (p.incidence.projective_plus p.moves _ _ _).mpr (vertex_pythagoras p g h k l)

def RayOutput (K : X → X → X → Prop) :=
  RatioOutput K ∧ ∀ e f o, ReturnsAt K e f o → RayGeometry (Links K) e o ∧
    ∀ L, ValueGraph (PositiveValues K) L → RayArithmetic (Links K) e L

theorem WholeComparison.rays (w : WholeComparison K) : RayOutput K := by
  refine ⟨w.ratios,?_⟩
  intro e f o r
  have d := links_tests r.datum
  exact ⟨ray_geometry d,fun _ v =>
    ray_arithmetic d ((orbit_measure_at r.datum).mp (w.positive_graph.mp v))⟩

theorem WholeComparison.reply_rays (w : WholeComparison K) (r : FullReply K L) : RayOutput L :=
  (w.fold r).1.rays

theorem ray_return (r : ReturnsAt K e f o) (a : Equivalent Q (Links K)) :
    RayOutput K ∧ RayGeometry Q e o ∧ RayArithmetic Q e (Returned Q e f o) := by
  have d := move_tests (links_tests r.datum) a.reverse
  exact ⟨(datum_full r.datum).rays,ray_geometry d,ray_arithmetic d (.inl (fun _ _ _ => Iff.rfl))⟩

#print axioms RayGeometry
#print axioms ray_geometry
#print axioms RayOutput
#print axioms WholeComparison.rays
#print axioms WholeComparison.reply_rays
#print axioms ray_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
