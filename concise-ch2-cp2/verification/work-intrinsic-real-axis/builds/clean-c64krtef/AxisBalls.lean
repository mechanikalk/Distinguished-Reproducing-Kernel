import ExtendEntry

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

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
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

/- A marked list of balls with unit-word centres. A pair is
   compatible if it cannot be separated, even when we have no
   chosen point of intersection. -/
def Compatible (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∀ j k, Mark Q e j → Mark Q e k → ∀ x y a b, U j x → U k y →
    Radius Q e j a → Radius Q e k b →
      ¬ ¬ ∃ v, Ball Q e x v a ∧ Ball Q e y v b

/- No positive rational neighbourhood at z excludes any member.
   The conclusion asks for neither an intersection witness nor a tail. -/
def Touches (Q : X → X → Prop) (e : X) (U : X → X → Prop) (z : X) :=
  ∀ j, Mark Q e j → ∀ x a, U j x → Radius Q e j a →
    ∀ t, Positive Q e t → ¬ ¬ ∃ v, Ball Q e x v a ∧ Ball Q e z v t

def Contact (Q : X → X → Prop) (e : X) :=
  ∀ U, Printed Q e e U → Compatible Q e U → ∃ z, Radial Q e z ∧ Touches Q e U z

/- Add a constant centre at every mark. The very same pair test
   must hold again. No convergence or fixed-point predicate occurs. -/
def Stationary (Q : X → X → Prop) (e : X) :=
  ∀ U, Printed Q e e U → RealAxis.Compatible Q e U →
    ∃ z, Radial Q e z ∧ RealAxis.Compatible Q e (fun j x => U j x ∨ x=z)

def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ (∃ t, Copies F e o t) ∧ Stationary (Links (Entries F)) e

#print axioms Compatible
#print axioms Touches
#print axioms Contact
#print axioms Stationary
#print axioms Test
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
