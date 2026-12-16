import RankLoop
import RankGerm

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
open MotionTest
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


/- A readout is seeded only by a comparison with the unit. Feeding
   the two reversed labels into the same table must return the origin. -/
def Readout (F : X → X → X) (e o : X) (U : X → X → Prop) :=
  let P := Links (Entries F)
  (∃ x, F (F x e) (F e x) = o ∧ Flow.Printed P e (F x e) U) ∧
  Flow.FastGraph P e U ∧
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit mate : Z → X),
    (∀ z, Projective.star P e (emit z) (mate z)) ∧
    ∀ n, Mark P e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph P e init (fun _ a b => next a=b) n z ∧ emit z=x

/- The first test asks only for an image of e surviving all prefixes,
   at some offset. Each zero cell on the axis must admit a readout
   giving exactly one of its endpoints as the sole image of e at o. -/
def UnitLaw (F : X → X → X) (e o : X) :=
  let K := Entries F
  (∀ U, Readout F e o U → ∃ c a, Left K e U c e a) ∧
  ∀ x y, Radial (Links K) e x → Radial (Links K) e y → F x y = o →
    ∃ U a, Readout F e o U ∧ (a=x ∨ a=y) ∧ ∀ b, Left K e U o e b ↔ b=a

def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ UnitLaw F e o

theorem readout_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Readout F e o U ↔ MotionTest.Trace (Links (Entries F)) e U := by
  have d := r.source.diagonal.tests
  apply Iff.trans _ (trace_iff d).symm
  constructor
  · rintro ⟨⟨x,t,h⟩,rest⟩
    exact ⟨⟨_,(loop_iff F r x e).mp t,h⟩,rest⟩
  rintro ⟨⟨i,g,h⟩,rest⟩
  obtain ⟨x,_,eq,l⟩ := (phase_labels F r i).mp g
  exact ⟨⟨x,l,eq.symm ▸ h⟩,rest⟩

theorem zero_cell (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x y : X) :
    F x y = o ↔ Links (Entries F) x y := by
  have tab := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  have h := compact_zero r.spine r.source.diagonal.tests.1.geometry.anchor ((tab x y _).mp rfl)
  exact ⟨fun eq => h.mp (eq.symm ▸ r.spine.origin),fun b => r.spine.pin (h.mpr b)⟩

theorem unit_at (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) :
    Left K e U o e x ↔ Intersects (Links K) e U x := by
  have p := r.spine
  have ex := ((datum_axis_orbit r.datum).1 _ ((p.aligned_axis x).mpr rx)).resolve_left
    (fun h => nx (h.symm ▸ p.origin))
  obtain ⟨M,N,g,me⟩ := ex
  constructor
  · intro live
    obtain ⟨z,add,h⟩ := (survives_unit r live).2
    have ops := Seed.moves p.incidence p.moves
    have base := ops.commute p.origin (ops.plus_zero rx p.origin)
    exact ops.cancel p.origin ((p.incidence.projective_plus p.moves _ _ _).mp add) base ▸ h
  intro h
  exact ((included_iff r g me).mpr h).1 _ _ me

theorem sole_image (r : ReturnsAt K e f o) (s : MotionTest.Reproduces K e o)
    (t : MotionTest.Trace (Links K) e U) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (h : Intersects (Links K) e U x) :
    ∀ b, Left K e U o e b ↔ b=x := by
  have run := (trace_iff r.source.diagonal.tests).mp t
  intro b
  constructor
  · intro l
    obtain ⟨z,add,hit⟩ := (survives_unit r l).2
    obtain rfl := regular_unique r run (s.1 U t) hit h
    have ops := Seed.moves r.spine.incidence r.spine.moves
    exact ops.single r.spine.origin ((r.spine.incidence.projective_plus r.spine.moves _ _ _).mp add)
      (ops.commute r.spine.origin (ops.plus_zero rx r.spine.origin))
  intro eq
  exact eq.symm ▸ (unit_at r rx nx).mpr h

#print axioms Readout
#print axioms UnitLaw
#print axioms Test
#print axioms readout_iff
#print axioms zero_cell
#print axioms unit_at
#print axioms sole_image
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
