import ReturnCubicLineRecord


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
/-- An interpretation of the arithmetic of a field stage in the fixed
    line of a frame. Totality on the stage suffices. -/
def ge_map (Q : X → X → Prop) (e f o : X) (P : G → X → Prop) : Prop :=
  (∀ a, ∃ x, P a x) ∧
  (∀ {a x y}, P a x → P a y → x=y) ∧
  (∀ {a x}, P a x → Adjoint Q e f x x) ∧
  P Base.zero o ∧ P Base.one e ∧
  (∀ {a b x y z}, P a x → P b y → P (a+b) z → Plus Q e f x y z) ∧
  (∀ {a b x y z}, P a x → P b y → P (a*b) z → Times Q e f x y z)

def ge_ordered (Q : X → X → Prop) (e f o : X) (P : G → X → Prop) : Prop :=
  ge_map Q e f o P ∧ ∀ {a x}, P a x → Base.pos a → SquareValue Q e f x

theorem ge_single (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₁ y) : x=y := m.2.1 i j

theorem ge_fixed (m : ge_map Q e f o P) (i : P a₁ x) : Adjoint Q e f x x :=
  m.2.2.1 i

theorem ge_zero (m : ge_map Q e f o P) : P Base.zero o := m.2.2.2.1

theorem ge_one (m : ge_map Q e f o P) : P Base.one e := m.2.2.2.2.1

theorem ge_plus (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ y) (k : P (a₁+a₂) z) :
    Plus Q e f x y z := m.2.2.2.2.2.1 i j k

theorem ge_times (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ y) (k : P (a₁*a₂) z) :
    Times Q e f x y z := m.2.2.2.2.2.2 i j k

theorem ge_neg (m : ge_map Q e f o P) (i : P a₁ x) (j : P (-a₁) y) :
    Plus Q e f x y o := ge_plus m i j (by rw [Base.addN]; exact ge_zero m)

#print axioms ge_map
#print axioms ge_ordered
#print axioms ge_single
#print axioms ge_fixed
#print axioms ge_zero
#print axioms ge_one
#print axioms ge_plus
#print axioms ge_times
#print axioms ge_neg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
