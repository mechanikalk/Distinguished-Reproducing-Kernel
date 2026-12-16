import ReturnCompletionRecord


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

/-- A countable presentation of the generated line. Several indices may give the same value. -/
def lim_listing (Q : X → X → Prop) (e f o : X) (D : Nat → X → Prop) :=
  (∀ n, ∃ z, D n z ∧ ∀ w, D n w → w=z) ∧
  (∀ n z, D n z → cb_constructible Q e f o z) ∧
  ∀ z, cb_constructible Q e f o z → ∃ n, D n z

/-- Weak limited principle of omniscience, for pointwise decidable predicates. -/
def lim_wlpo : Prop :=
  ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) → (∀ n, ¬ P n) ∨ ¬ (∀ n, ¬ P n)

/-- A sequence of points given by its graph, without a choice function. -/
def lim_sequence (S : Nat → X → Prop) :=
  ∀ n, ∃ z, S n z ∧ ∀ w, S n w → w=z

/-- The order limit test for increasing compact radial readings in a frame. -/
def lim_rise (Q : X → X → Prop) (e f o : X) :=
  ∀ S : Nat → X → Prop, lim_sequence S →
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n z w, S n z → S (n+1) w → NormBelow Q e f z w) →
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b

#print axioms lim_listing
#print axioms lim_wlpo
#print axioms lim_sequence
#print axioms lim_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
