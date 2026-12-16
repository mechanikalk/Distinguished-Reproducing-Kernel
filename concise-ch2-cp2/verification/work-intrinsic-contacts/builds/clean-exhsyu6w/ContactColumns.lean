import ContactUnit
import ContactPaired
import ContactFlag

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

/- This condition ties the output to its adjoint only along the stream
   used for this column. It makes no choice on the entire carrier. -/
def ColumnWitness (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) (y : X) :=
  ∃ i U, Generator Q e i ∧ Printed Q e i U ∧ FastGraph Q e U ∧ PairedLive Q e f U ∧
    ∀ z, ¬ Q y z → ¬ Readings.Observed Q e A U z

def Columns (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) :=
  ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    ColumnWitness Q e f A x ∨ ColumnWitness Q e f A y

theorem forget_column (w : ColumnWitness Q e f A y) : Readings.Compatible Q e A y := by
  obtain ⟨_,_,gi,pr,fast,emit,veto⟩ := w
  exact ⟨_,⟨⟨_,gi,pr⟩,fast,paired_live emit⟩,veto⟩

theorem pair_column (twin : TwinRepresentative Q e f) (w : Readings.Compatible Q e A y) :
    ColumnWitness Q e f A y := by
  obtain ⟨_,⟨⟨_,gi,pr⟩,fast,emit⟩,veto⟩ := w
  exact ⟨_,_,gi,pr,fast,paired_of_twin twin emit,veto⟩

theorem contacts_of_columns (w : Columns Q e f A) : Readings.Contacts Q e A :=
  fun x y rx ry xy => (w x y rx ry xy).imp forget_column forget_column

theorem full_columns (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (b : Basis.Full Q e f i) : Columns Q e f A := by
  obtain ⟨motion,test,c⟩ := full_readings d g b
  have twin := (readings_force d g motion test c).1
  exact fun x y rx ry xy => (c x y rx ry xy).imp (pair_column twin) (pair_column twin)

theorem columns_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    Readings.MovesFrame Q e f ∧ UnitStreams Q e ∧ Columns Q e f A ↔ ∃ i, Basis.Full Q e f i := by
  constructor
  · rintro ⟨m,s,c⟩
    exact (unit_iff d g).mp ⟨m,s,contacts_of_columns c⟩
  rintro ⟨i,b⟩
  exact ⟨((unit_iff d g).mpr ⟨i,b⟩).1,full_unit d b,full_columns d g b⟩

#print axioms ColumnWitness
#print axioms Columns
#print axioms forget_column
#print axioms pair_column
#print axioms contacts_of_columns
#print axioms full_columns
#print axioms columns_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
