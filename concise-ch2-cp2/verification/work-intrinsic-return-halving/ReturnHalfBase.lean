import ReturnBisectRecord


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

/-- A nested family has a common point. -/
def hr_hit (Q : X → X → Prop) (e o : X) :=
  ∀ D, dy_chain Q e o D → ∃ x, dy_common Q e D x

/-- No two distinct points meet one nested family. -/
def hr_single (Q : X → X → Prop) (e o : X) :=
  ∀ D, dy_chain Q e o D → ∀ x y, dy_common Q e D x → dy_common Q e D y → x=y

/-- Every fixed scalar lies below a mark reached from zero in unit steps. -/
def hr_bounded (Q : X → X → Prop) (e f : X) :=
  ∀ x, Adjoint Q e f x x → ∃ i, Projective.Mark Q e i ∧ NormBelow Q e f x i

/-- The order has no fixed upper bound for all unit marks. -/
def hr_unbounded (Q : X → X → Prop) (e f : X) :=
  ∀ x, Adjoint Q e f x x → (∀ i, Projective.Mark Q e i → NormBelow Q e f i x) → False

/-- Each point has a name in a numbered list. -/
def hr_listed (X : Type) := ∃ g : Nat → X, ∀ x, ∃ n, g n=x

theorem hr_split : dy_law Q e o ↔ hr_hit Q e o ∧ hr_single Q e o := by
  constructor
  · intro law
    constructor
    · intro D d
      obtain ⟨x,m,_⟩ := law D d
      exact ⟨x,m⟩
    intro D d x y mx my
    obtain ⟨_,_,pin⟩ := law D d
    exact (pin x mx).trans (pin y my).symm
  rintro ⟨hit,one⟩ D d
  obtain ⟨x,m⟩ := hit D d
  exact ⟨x,m,fun y my => one D d y x my m⟩

#print axioms hr_hit
#print axioms hr_single
#print axioms hr_bounded
#print axioms hr_unbounded
#print axioms hr_listed
#print axioms hr_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
