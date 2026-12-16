import ReturnHalfRecord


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

/-- Start at the output of a constant row. Repeatedly feed the
    current output into both slots of the same compact table. -/
def rv_tick (K : X → X → X → Prop) (i : X) :=
  ∀ V : X → Prop, (∀ o e, ConstantRow K o e → V e) →
    (∀ x y, V x → K x x y → V y) → V i

def rv_top (K : X → X → X → Prop) (U : X → Prop) (b : X) :=
  ∀ x, U x → Range.Precedes K x b

/-- A single point gives exactly the common upper comparisons. -/
def rv_reply (K : X → X → X → Prop) (U : X → Prop) :=
  ∃ x, ∀ b, Range.Precedes K x b ↔ rv_top K U b

/-- Every bounded collection of points has a representative
    for all its common upper comparisons. -/
def rv_closed (K : X → X → X → Prop) :=
  ∀ U : X → Prop, (∃ b, rv_top K U b) → rv_reply K U

/-- Stages at the table's own ticks. Each stage has a largest
    radius, retains its predecessors, and exceeds the old radii. -/
def rv_growth (K : X → X → X → Prop) (S : X → X → Prop) :=
  (∀ i, rv_tick K i → ∃ x, S i x ∧ rv_top K (S i) x) ∧
  (∀ i j, rv_tick K i → K i i j → ∀ x, S i x → S j x) ∧
  ∀ i j, rv_tick K i → K i i j → ∃ x, S j x ∧ ∀ y, S i y → ¬ Range.Precedes K x y

def rv_seen (K : X → X → X → Prop) (S : X → X → Prop) (x : X) :=
  ∃ i, rv_tick K i ∧ S i x

def rv_return (K : X → X → X → Prop) :=
  ∀ S, rv_growth K S → (∃ b, rv_top K (rv_seen K S) b) → rv_reply K (rv_seen K S)

/-- Ordinary numbered stages used to verify the geometric indexing. -/
def rv_stages (K : X → X → X → Prop) (S : Nat → X → Prop) :=
  (∀ n, ∃ x, S n x ∧ rv_top K (S n) x) ∧
  (∀ n x, S n x → S (n+1) x) ∧
  ∀ n, ∃ x, S (n+1) x ∧ ∀ y, S n y → ¬ Range.Precedes K x y

def rv_numbered (K : X → X → X → Prop) :=
  ∀ S, rv_stages K S → (∃ b, rv_top K (fun x => ∃ n, S n x) b) →
    rv_reply K (fun x => ∃ n, S n x)

#print axioms rv_tick
#print axioms rv_top
#print axioms rv_reply
#print axioms rv_closed
#print axioms rv_growth
#print axioms rv_seen
#print axioms rv_return
#print axioms rv_stages
#print axioms rv_numbered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
