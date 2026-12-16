import ContactObserve
import ContactSpin
import ContactProject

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

/- Readings.Recurrent readings supply actual observations before any incidence
   motion, conjugation representative or full point limit is available. -/
theorem actual (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : Readings.Recurrent Q e A)
    (gi : Generator Q e i) (pr : Printed Q e i U) (fast : FastGraph Q e U) :
    ∃ x, Readings.Observed Q e A U x := by
  obtain ⟨j,ai,ij,sum⟩ := generator_phase h.spine h.anchor ab gi
  obtain ⟨pr',fast'⟩ := spin h ab ai ij sum pr fast
  obtain ⟨_,u⟩ := test i gi U pr fast
  obtain ⟨_,v⟩ := test i gi _ pr' fast'
  obtain ⟨a,ra,ua⟩ := real_recurs h ab g u
  obtain ⟨b,rb,vb⟩ := real_recurs h ab g v
  exact see_pair h ab g ai ij sum ra rb ua vb

theorem determines_contact (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : Readings.Recurrent Q e A)
    (rx : Radial Q e x) (yx : Q y x) (c : Readings.Compatible Q e A y) :
    ∃ U, Continuity.Source Q e U ∧ ∀ z, Readings.Observed Q e A U z ↔ z=x := by
  obtain ⟨U,src,veto⟩ := c
  obtain ⟨i,gi,pr⟩ := src.1
  obtain ⟨z,see⟩ := actual h ab g test gi pr src.2.1
  have only {w : X} := column_only (z:=w) h g rx yx veto
  exact ⟨U,src,fun w => ⟨only,fun a => a.symm ▸ (only see) ▸ see⟩⟩

#print axioms actual
#print axioms determines_contact
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
