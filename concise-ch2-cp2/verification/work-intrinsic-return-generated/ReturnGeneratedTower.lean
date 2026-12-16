import ReturnGeneratedRational
import ReturnGeneratedStep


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
open Concise.FieldModel.Ordered

theorem ge_insert (h : rf_law Q e o) (s : Start Q e f o) (A : Floor) (a : A.L.F)
    (k : ∃ P : A.L.F → X → Prop, ge_ordered Q e f o P) :
    ∃ T : (insertRoot A a).B.L.F → X → Prop, ge_ordered Q e f o T := by
  let U : Insertion A a → Prop := fun d => ∃ T : d.B.L.F → X → Prop, ge_ordered Q e f o T
  change U (insertRoot A a)
  unfold insertRoot
  dsimp only
  split
  · cases Roots.find a with
    | inl y => exact k
    | inr b =>
      obtain ⟨P,m⟩ := k
      exact ge_step h s A.order ⟨a,by assumption,b.down⟩ m
  exact k

theorem ge_insert_both (h : rf_law Q e o) (s : Start Q e f o) (A : Floor) (a : A.L.F)
    (k : ∃ P : A.L.F → X → Prop, ge_ordered Q e f o P) :
    ∃ T : (both A a).B.L.F → X → Prop, ge_ordered Q e f o T :=
  ge_insert h s (insertRoot A a).B ((insertRoot A a).map.send (Base.one+a*a))
    (ge_insert h s A a k)

/-- Each finite stage can be interpreted. No family of simultaneous
    choices of these interpretations is requested. -/
theorem ge_stage (h : rf_law Q e o) (s : Start Q e f o) (n : Nat) :
    ∃ P : series.At n → X → Prop, ge_ordered Q e f o P := by
  induction n with
  | zero => exact ge_rational s
  | succ n ih =>
    exact ge_insert_both h s (Concise.FieldModel.Ordered.levels n).A
      ((Concise.FieldModel.Ordered.levels n).get n) ih

#print axioms ge_insert
#print axioms ge_insert_both
#print axioms ge_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
