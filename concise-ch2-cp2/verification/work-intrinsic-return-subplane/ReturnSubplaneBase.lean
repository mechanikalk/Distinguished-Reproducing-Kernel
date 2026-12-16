import ReturnGeneratedRecord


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- An arithmetic comparison covering the source axis.
    It need only cover its own image on the target axis. -/
def gp_axis (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) : Prop :=
  cx_ring Q e f R E F (Radial Q e) (fun y => ∃ x, T x y) T ∧
  (∀ {x y}, T x y → Radial R E y) ∧
  (∀ {x y a b}, T x a → T y b → (Adjoint Q e f x y ↔ Adjoint R E F a b)) ∧
  T e E ∧ (∀ {x y z}, T x y → T x z → y=z) ∧ (∀ {x y z}, T x z → T y z → x=y)

/-- Lift the same scalar comparison on both grid coordinates. -/
def gp_grid (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∃ a b c d, Grid Q e f a b x ∧ Grid R E F c d y ∧ T a c ∧ T b d

theorem gp_left (m : gp_axis Q e f R E F T) (i : T x x') : Radial Q e x := (m.1.1 i).1

theorem gp_right (m : gp_axis Q e f R E F T) (i : T x x') : Radial R E x' := m.2.1 i

theorem gp_one (m : gp_axis Q e f R E F T) : T e E := m.2.2.2.1

theorem gp_single (m : gp_axis Q e f R E F T) (i : T x x') (j : T x y') : x'=y' :=
  m.2.2.2.2.1 i j

theorem gp_inj (m : gp_axis Q e f R E F T) (i : T x x') (j : T y x') : x=y :=
  m.2.2.2.2.2 i j

theorem gp_total (m : gp_axis Q e f R E F T) (rx : Radial Q e x) :
    ∃ y, T x y := m.1.2.1 x rx

theorem gp_add (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') (l : T z z') :
    Plus Q e f x y z ↔ Plus R E F x' y' z' := m.1.2.2.2.1 i j l

theorem gp_mul (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') (l : T z z') :
    Times Q e f x y z ↔ Times R E F x' y' z' := m.1.2.2.2.2 i j l

theorem gp_star (m : gp_axis Q e f R E F T) (i : T x x') (j : T y y') :
    Adjoint Q e f x y ↔ Adjoint R E F x' y' := m.2.2.1 i j

#print axioms gp_axis
#print axioms gp_grid
#print axioms gp_left
#print axioms gp_right
#print axioms gp_one
#print axioms gp_single
#print axioms gp_inj
#print axioms gp_total
#print axioms gp_add
#print axioms gp_mul
#print axioms gp_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
