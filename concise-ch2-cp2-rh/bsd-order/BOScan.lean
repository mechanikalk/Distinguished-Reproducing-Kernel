import BTReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Add the observation at each new positive row that divides d.
    Taking d blank reads every positive row. -/
def BOScan (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (d n s : X) : Prop :=
  ∀ P : X → X → Prop,
    (∀ a u, SameRow Q a o → SameRow Q u o → P a u) →
    (∀ a b u v, rc_count Q e o a → P a u → IntrinsicSum Q a e b →
      ((CountDvd Q e o b d ∧ ∃ t, F b t ∧ IntrinsicSum Q u t v) ∨
        (¬ CountDvd Q e o b d ∧ SameRow Q u v)) → P b v) → P n s

theorem bo_start (ao : SameRow Q a o) (so : SameRow Q s o) :
    BOScan Q e o F d a s := fun _ first _ => first a s ao so

theorem bo_next (ha : rc_count Q e o a) (old : BOScan Q e o F d a u)
    (ab : IntrinsicSum Q a e b)
    (step : (CountDvd Q e o b d ∧ ∃ t, F b t ∧ IntrinsicSum Q u t v) ∨
      (¬ CountDvd Q e o b d ∧ SameRow Q u v)) :
    BOScan Q e o F d b v :=
  fun S first next => next a b u v ha (old S first next) ab step

theorem bo_cases (read : BOScan Q e o F d n v) :
    (SameRow Q n o ∧ SameRow Q v o) ∨
      ∃ a u, rc_count Q e o a ∧ BOScan Q e o F d a u ∧ IntrinsicSum Q a e n ∧
        ((CountDvd Q e o n d ∧ ∃ t, F n t ∧ IntrinsicSum Q u t v) ∨
          (¬ CountDvd Q e o n d ∧ SameRow Q u v)) := by
  refine (read (fun b s => BOScan Q e o F d b s ∧
    ((SameRow Q b o ∧ SameRow Q s o) ∨
      ∃ a u, rc_count Q e o a ∧ BOScan Q e o F d a u ∧ IntrinsicSum Q a e b ∧
        ((CountDvd Q e o b d ∧ ∃ t, F b t ∧ IntrinsicSum Q u t s) ∨
          (¬ CountDvd Q e o b d ∧ SameRow Q u s)))) ?_ ?_).2
  · exact fun _ _ ao so => ⟨bo_start ao so,.inl ⟨ao,so⟩⟩
  exact fun a _ u _ ha old ab step =>
    ⟨bo_next ha old.1 ab step,.inr ⟨a,u,ha,old.1,ab,step⟩⟩

/-- The endpoint itself is the divisibility test. -/
def BODiv (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (x y : X) : Prop :=
  BOScan Q e o F x x y

/-- The second running sum includes the newest first sum. -/
def BOTotal (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : X → X → Prop :=
  BOScan Q e o (BOScan Q e o F o) o

#print axioms BOScan
#print axioms bo_start
#print axioms bo_next
#print axioms bo_cases
#print axioms BODiv
#print axioms BOTotal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
