import RHPowersFace
import RHRivalModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel
open Concise.FieldModel.Euclid (Complex Line)
open Concise.FieldModel.Ordered (series)

/-- The stage bounds already present in the ordered model suffice.
    Any predicate containing zero and closed under adding one contains
    a majorant of x with an explicit square remainder. -/
theorem approach_bound (x : Line) (B : Line → Prop)
    (start : B 𝟘) (step : ∀ y, B y → B (y + 𝟙)) :
    ∃ y t : Line, B y ∧ x + t*t = y := by
  obtain ⟨m,a,h⟩ := series.represent x
  obtain ⟨n,p⟩ := (Ordered.levels m).A.bound a
  let num := @Ordered.numeral (series.At m) ((series.level m).L.field)
  have reaches (j : Nat) : B (series.atStage m (num j)) := by
    induction j with
    | zero =>
      exact (series.zero_at m) ▸ start
    | succ j ih =>
      have hs := step _ ih
      change B (series.add (series.atStage m (num j)) series.one) at hs
      rw [series.one_at m,series.at_add] at hs
      exact hs
  let y : Line := series.atStage m (num n)
  have positive : Ordered.nonneg (series.add y (series.neg x)) := by
    unfold y
    rw [← h,series.at_neg,series.at_add]
    exact (Ordered.sign_at m _).mpr p
  obtain ⟨t,sq⟩ := (Euclid.square_iff (y + -x)).mp positive
  refine ⟨y,t,reaches n,?_⟩
  rw [sq]
  fring

#print axioms approach_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
