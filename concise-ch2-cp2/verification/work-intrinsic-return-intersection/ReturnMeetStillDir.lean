import ReturnMeetStillFrame

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- A direction is labelled by the point with a loop and the point
with no loop. Some labels may have identical incidence rows. -/
def mt_st_dir (Q : X → X → Prop) (a b : X) :=
  Q a a ∧ ¬ Q b a ∧ ¬ Q b b ∧ (∃ t, Q b t) ∧ (¬ ∃ t, Q a t ∧ Q b t) ∧
  (∀ t, Radial Q a t → SameRow Q t a ∨ SameRow Q t b) ∧
  (∀ x, Q x a ∨ Q x b ∨ sx_quiet Q a x)

/-- On every direction the parallel motion acts by the identity or
one of the two cyclic permutations of the three possible answers. -/
def mt_st_rot (Q M : X → X → Prop) :=
  Generation.Parallel Q M ∧ ∀ a b, mt_st_dir Q a b →
    (∀ x y, M x y → Same Q a x y) ∨
    (∀ x y, M x y → (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧
      (sx_quiet Q a x ↔ Q y a)) ∨
    (∀ x y, M x y → (Q x a ↔ sx_quiet Q a y) ∧ (Q x b ↔ Q y a) ∧
      (sx_quiet Q a x ↔ Q y b))

#print axioms mt_st_dir
#print axioms mt_st_rot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

