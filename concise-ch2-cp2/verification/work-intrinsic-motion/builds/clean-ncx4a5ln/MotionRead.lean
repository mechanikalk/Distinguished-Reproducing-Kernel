import MotionCharts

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


/- The unique exceptional chart records the value of the run. In that
   chart neither side has even one surviving nonzero input. -/
theorem failure_iff (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (reg : Regular K e U) (rc : Radial (Links K) e c) (hit : Intersects (Links K) e U z) :
    ¬ Returns K e U c ↔ Projective.plus (Links K) e c z o := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have rz := Escape.run_radial d ((axis_run d).mp run) hit
  have plus := p.incidence.projective_plus p.moves
  constructor
  · intro failed
    obtain ⟨a,ca⟩ := ops.sum_exists p.origin rc rz
    rcases p.split ca.1 with zero|nz
    · obtain rfl := p.pin zero
      exact (plus _ _ _).mpr ca
    have sh := (plus _ _ _).mpr ca
    obtain ⟨_,_,g,me⟩ := shift_pair r sh nz
    exact (failed (recombine r g me sh hit (fun _ h => regular_unique r run reg h hit))).elim
  intro co g
  obtain ⟨a,l⟩ := g.1.1 e
  obtain ⟨nz,t,ct,h⟩ := survives_unit r l
  obtain rfl := regular_unique r run reg h hit
  exact nz ((ops.single p.origin ((plus _ _ _).mp co) ((plus _ _ _).mp ct)) ▸ p.origin)

theorem lost_chart (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (reg : Regular K e U) :
    let P := Links K
    ∃ c, Radial P e c ∧ ¬ Returns K e U c ∧
      (∀ b, Radial P e b → ¬ Returns K e U b → b=c) ∧
      (∀ z, Intersects P e U z ↔ Projective.plus P e c z o) ∧
      ∀ x y, ¬ Origin P x → ¬ Left K e U c x y ∧ ¬ Right K e U c x y := by
  intro P
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨z,hit,only⟩ := (regular_iff r run).mp reg
  have rz := Escape.run_radial d ((axis_run d).mp run) hit
  obtain ⟨c,h⟩ := ops.solve p.origin rz (zero_axis p.origin)
  have rc := ((plus _ _ _).mpr h).2.1
  have co := (plus _ _ _).mpr (ops.commute p.origin h)
  have lost := (failure_iff r run reg rc hit).mpr co
  refine ⟨c,rc,lost,?_,?_,?_⟩
  · intro b rb fail
    have bo := (failure_iff r run reg rb hit).mp fail
    exact ops.cancel p.origin (ops.commute p.origin ((plus _ _ _).mp bo)) h
  · intro y
    exact ⟨fun g => (only _ g).symm ▸ co,
      fun t => (ops.cancel p.origin ((plus _ _ _).mp co) ((plus _ _ _).mp t)) ▸ hit⟩
  intro x y nz
  constructor
  · intro l
    obtain ⟨a,b,_,_,g,me,_,add,ha⟩ := persist_left r l nz
    obtain rfl := only a ha
    exact lost (recombine r g me add hit only)
  intro b'
  obtain ⟨a,b,_,_,g,me,_,add,ha⟩ := persist_right r b' nz
  obtain rfl := only a ha
  exact lost (recombine r g me add hit only)

#print axioms failure_iff
#print axioms lost_chart
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
