import MotionPhase
import MotionOrbit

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


/- The starting phase is recognized by one incidence with the point's
   projective conjugate. No scalar field or generator is an input. -/
def Trace (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  (∃ i j, Projective.star Q e i j ∧ Q i j ∧ Flow.Printed Q e i U) ∧
  Flow.FastGraph Q e U ∧
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit mate : Z → X),
    (∀ z, Projective.star Q e (emit z) (mate z)) ∧
    ∀ n, Mark Q e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) n z ∧ emit z=x

theorem trace_iff (d : DualTests Q e f o) : Trace Q e U ↔ AxisRun Q e U := by
  constructor
  · rintro ⟨⟨i,j,s,t,w⟩,rest⟩
    exact ⟨⟨i,(generator_edge d).mpr ⟨j,s,t⟩,w⟩,rest⟩
  rintro ⟨⟨i,g,w⟩,rest⟩
  obtain ⟨j,s,t⟩ := (generator_edge d).mp g
  exact ⟨⟨i,j,s,t,w⟩,rest⟩

theorem seen_zero_shift (d : DualTests Q e f o) (rx : Radial Q e x) (ry : Radial Q e y)
    (xy : Q x y) :
    Seen Q e x ↔ ∃ U, Trace Q e U ∧ (Intersects Q e U x ∨ Intersects Q e U y) := by
  apply (seen_edge d rx ry xy).trans
  constructor
  · rintro ⟨V,g,t⟩
    exact ⟨V,(trace_iff d).mpr g,t.elim
      (fun q => .inr ((Marks.by_tag d rx ry (.inl xy)).mp q))
      (fun q => .inl ((Marks.by_tag d ry rx (.inl (d.1.geometry.spine.symmetric xy))).mp q))⟩
  rintro ⟨V,g,t⟩
  exact ⟨V,(trace_iff d).mp g,t.elim
    (fun q => .inr ((Marks.by_tag d ry rx (.inl (d.1.geometry.spine.symmetric xy))).mpr q))
    (fun q => .inl ((Marks.by_tag d rx ry (.inl xy)).mpr q))⟩

#print axioms Trace
#print axioms trace_iff
#print axioms seen_zero_shift
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
