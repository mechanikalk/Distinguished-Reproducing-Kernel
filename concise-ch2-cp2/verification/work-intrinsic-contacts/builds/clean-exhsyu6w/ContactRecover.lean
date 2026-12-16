import ContactPin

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

/- The motion and two observation tests are simultaneous. The rational
   separation test of the previous criterion is now a conclusion. -/
theorem recover (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (motion : Readings.MovesFrame Q e f) (test : Readings.Recurrent Q e A) (c : Readings.Contacts Q e A) :
    Readings.Distinguishes Q e A ∧ Periodic Q e f ∧ Comparable Q e A ∧
    TwinRepresentative Q e f ∧ Continuity.Cover Q e ∧ Filled Q e ∧
    Continuity.Separated Q e f ∧ Continuity.Stable Q e ∧ (∃ i, Generator Q e i) ∧
    ∀ i, Generator Q e i → Basis.Full Q e f i := by
  have still := contacts_still d g motion test c
  have all := readings_force d g still test c
  obtain ⟨_,b⟩ := (readings_iff d g).mp ⟨still,test,c⟩
  have order := full_order d g b
  exact ⟨full_distinguishes d g b,order.1,order.2,all⟩

theorem recovery_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    Readings.MovesFrame Q e f ∧ Readings.Recurrent Q e A ∧ Readings.Contacts Q e A ↔ ∃ i, Basis.Full Q e f i := by
  constructor
  · rintro ⟨motion,test,c⟩
    exact (readings_iff d g).mp ⟨contacts_still d g motion test c,test,c⟩
  intro b
  obtain ⟨motion,_,rest⟩ := (Readings.frame_iff d g).mpr b
  exact ⟨motion,rest⟩

theorem separation_from_contacts (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (motion : Readings.MovesFrame Q e f) (test : Readings.Recurrent Q e A) (c : Readings.Contacts Q e A) :
    Readings.Distinguishes Q e A := by
  obtain ⟨_,b⟩ := (recovery_iff d g).mp ⟨motion,test,c⟩
  exact full_distinguishes d g b

#print axioms recover
#print axioms recovery_iff
#print axioms separation_from_contacts
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
