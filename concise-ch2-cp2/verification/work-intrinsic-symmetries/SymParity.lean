import SymOrder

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

namespace SymmetryTest
open RankTest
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


/- false keeps the order and true reverses it. The relation avoids
   extracting a choice of witnesses from Prop. -/
def OrderBit (K : X → X → X → Prop) (D : X → X → Prop) (b : Bool) :=
  if b then Crosses K D else Transport K D

theorem unique_bit (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (g : Corresponds D (Entries F) (Entries F)) :
    ∃ b, OrderBit (Entries F) D b ∧ ∀ c, OrderBit (Entries F) D c → c=b := by
  rcases ((label_order F r s).mp g).2 with keep|rev
  · refine ⟨false,keep,?_⟩
    intro c hc
    cases c
    · rfl
    exact (exclusive F r s ⟨keep,hc⟩).elim
  refine ⟨true,rev,?_⟩
  intro c hc
  cases c
  · exact (exclusive F r s ⟨hc,rev⟩).elim
  rfl

theorem compose_bit {b c : Bool} (u : OrderBit K D b) (v : OrderBit K M c) :
    OrderBit K (Chain D M) (Bool.xor b c) := by
  cases b <;> cases c
  · exact label_chain u v
  · exact Crosses.after v u
  · exact Crosses.before u v
  exact Crosses.chain u v

theorem both_bits (r : ReturnsAt K e f o) (b : Bool) :
    ∃ D, Corresponds D K K ∧ OrderBit K D b := by
  cases b
  · refine ⟨Eq,corresponds_identity _,?_⟩
    change Transport K Eq
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl _
    exact Iff.rfl
  exact ⟨_,(mirror_graph r).1,(mirror_graph r).2⟩

#print axioms OrderBit
#print axioms unique_bit
#print axioms compose_bit
#print axioms both_bits
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
