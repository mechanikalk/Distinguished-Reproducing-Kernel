import ContactRecover
import ContactScalar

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The only infinite recurrence test used below. The expression alphabet
   has its third symbol interpreted as the unit. The tolerance and the
   indices are drawn on the same marked line. -/
def UnitStreams (Q : X → X → Prop) (e : X) :=
  ∀ U, Printed Q e e U → FastGraph Q e U → ∃ a,
    ∀ t, Flow.Positive Q e t → ∀ n, Mark Q e n →
      ∃ k x, Mark Q e k ∧ Later Q e n k ∧ U k x ∧ Ball Q e x a t

theorem unit_recurrent (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : UnitStreams Q e) : Readings.Recurrent Q e A := by
  intro i gi U pr fast
  have print := printed_real h ab g gi pr
  have speed := projected_fast h ab g gi pr fast
  obtain ⟨a,late⟩ := test _ print speed
  refine ⟨a,?_⟩
  intro t pt n mn
  obtain ⟨k,b,mk,nk,⟨x,u,read⟩,ball⟩ := late t pt n mn
  exact ⟨k,x,b,mk,nk,u,read,ball⟩

theorem full_unit (d : DualTests Q e f o) (b : Basis.Full Q e f i) : UnitStreams Q e := by
  have g : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨act,recur,c⟩ := full_readings d g b
  have m := twin_mobile d (readings_force d g act recur c).1
  intro U pr fast
  have written := reprint i pr
  obtain ⟨x,lim⟩ := b.limits.finish written fast
  refine ⟨x,?_⟩
  intro t pt n mn
  have late : Tail Q e (Later Q e n) := ⟨n,mn,fun _ _ a => a⟩
  obtain ⟨k,mk,nk,v⟩ := take_sample m (both_tails m late (at_end lim pt))
  obtain ⟨z,u⟩ := printed_samples b.intrinsic.basic written k mk
  exact ⟨k,z,mk,nk,u,v z u⟩

theorem unit_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    Readings.MovesFrame Q e f ∧ UnitStreams Q e ∧ Readings.Contacts Q e A ↔ ∃ i, Basis.Full Q e f i := by
  have h := d.1.geometry
  constructor
  · rintro ⟨m,u,c⟩
    exact (recovery_iff d g).mp ⟨m,unit_recurrent h (dilation_order h.spine h.anchor d.2) g u,c⟩
  rintro ⟨i,b⟩
  obtain ⟨m,_,c⟩ := (recovery_iff d g).mpr ⟨i,b⟩
  exact ⟨m,full_unit d b,c⟩

#print axioms UnitStreams
#print axioms unit_recurrent
#print axioms full_unit
#print axioms unit_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
