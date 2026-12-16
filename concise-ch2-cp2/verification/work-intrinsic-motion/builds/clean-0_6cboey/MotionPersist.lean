import MotionChart

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The supporting motions may depend on the prefix. Off the origin the
   one surviving entry pins the scale for all prefixes, on either side. -/
theorem persist_left (r : ReturnsAt K e f o) (h : Left K e U c x u)
    (nz : ¬ Origin (Links K) x) :
    ∃ z a M N, LinkedPair K M N ∧ M e a ∧ M x u ∧
      Projective.plus (Links K) e c z a ∧ Intersects (Links K) e U z := by
  have p := r.spine
  obtain ⟨M,N,⟨g,z,a,me,add,_⟩,mx⟩ := h o (.zero p.origin)
  refine ⟨z,a,M,N,g,me,mx,add,?_⟩
  intro j mj
  obtain ⟨T,W,⟨t,b,w,te,plus,fit⟩,tx⟩ := h j mj
  obtain rfl := pin_left p g t nz mx tx me te
  have hplus := p.incidence.projective_plus p.moves
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((hplus _ _ _).mp add) ((hplus _ _ _).mp plus)
  exact fit j mj (pass_self p mj)

theorem persist_right (r : ReturnsAt K e f o) (h : Right K e U c x u)
    (nz : ¬ Origin (Links K) x) :
    ∃ z a M N, LinkedPair K M N ∧ M e a ∧ N x u ∧
      Projective.plus (Links K) e c z a ∧ Intersects (Links K) e U z := by
  have p := r.spine
  obtain ⟨M,N,⟨g,z,a,me,add,_⟩,mx⟩ := h o (.zero p.origin)
  refine ⟨z,a,M,N,g,me,mx,add,?_⟩
  intro j mj
  obtain ⟨T,W,⟨t,b,w,te,plus,fit⟩,tx⟩ := h j mj
  obtain rfl := pin_right r.source.diagonal.tests g t nz mx tx me te
  have hplus := p.incidence.projective_plus p.moves
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((hplus _ _ _).mp add) ((hplus _ _ _).mp plus)
  exact fit j mj (pass_self p mj)

theorem survives_unit (r : ReturnsAt K e f o) (h : Left K e U c e a) :
    ¬ Origin (Links K) a ∧ ∃ z, Projective.plus (Links K) e c z a ∧
      Intersects (Links K) e U z := by
  obtain ⟨z,b,M,N,g,me,ma,add,hit⟩ := persist_left r h r.spine.unit
  obtain rfl := pin_left r.spine g g r.spine.unit me me me ma
  exact ⟨fun o' => r.spine.unit ((g.zero me).mpr o'),z,add,hit⟩

theorem simultaneous (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    (∃ c a, Left K e U c e a) ↔ (∃ z, Intersects (Links K) e U z) := by
  constructor
  · rintro ⟨c,a,h⟩
    obtain ⟨z,_,hit⟩ := (survives_unit r h).2
    exact ⟨z,hit⟩
  rintro ⟨z,hit⟩
  have d := r.source.diagonal.tests
  obtain ⟨c,a,M,N,_,g,me,add⟩ :=
    can_shift r (Escape.run_radial d ((axis_run d).mp run) hit)
  exact ⟨c,a,(keep_pair g me add hit).1 _ _ me⟩

#print axioms persist_left
#print axioms persist_right
#print axioms survives_unit
#print axioms simultaneous
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
