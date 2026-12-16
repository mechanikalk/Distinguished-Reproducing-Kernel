import FibreEntry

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

namespace EscapeVeto
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A single run with no intersection has no observation either. Hence
   the very same run passes every column veto, while recurrence would
   give an observation of that run and thus an intersection. -/
theorem veto (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (miss : ∃ U, PairedRun Q e f U ∧ ∀ x, ¬ Intersects Q e U x) :
    (∀ y, ColumnWitness Q e f A y) ∧ Columns Q e f A ∧ Readings.Contacts Q e A ∧
      ¬ Readings.Recurrent Q e A ∧ ¬ UnitStreams Q e := by
  obtain ⟨U,⟨i,gi,pr,speed,live⟩,none⟩ := miss
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have unseen (x : X) : ¬ Readings.Observed Q e A U x :=
    fun v => none x ((paired_intersects d g gi pr speed live).mp v)
  have every (y : X) : ColumnWitness Q e f A y :=
    ⟨i,U,gi,pr,speed,live,fun x _ => unseen x⟩
  have columns : Columns Q e f A := fun x _ _ _ _ => .inl (every x)
  have fail : ¬ Readings.Recurrent Q e A := by
    intro r
    obtain ⟨x,v⟩ := actual h ab g r gi pr speed
    exact unseen x v
  exact ⟨every,columns,contacts_of_columns columns,fail,
    fun u => fail (unit_recurrent h ab g u)⟩

#print axioms veto
end EscapeVeto
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

