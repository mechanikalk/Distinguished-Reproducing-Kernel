import RHSpinAxisEdge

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Reconstruct the entire perpendicular motion directly from a
    pointwise existence test. It carries f to e, including those
    literal names. No relation to act as a motion is an input. -/
theorem spin_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    hs_perp_motion Q (fun x u => TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) ∧
    (TurnAt Q f e f e ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q e j e f) := by
  obtain ⟨v,fv,all⟩ := total f
  have row := spin_unit sym loop ff fe eq fv
  refine ⟨⟨⟨total,spin_onto sym loop run ff fe eq total,?_⟩,?_⟩,
    spin_rename fv row,fun k ek => spin_change row (all k ek)⟩
  · intro x y u w xu yw
    exact spin_compare sym loop run ff fe eq total xu yw
  intro x u xu y yx yu
  exact (spin_quiet sym).mp xu.1.1 y (frame_direction.mpr (total_aligned_flip yx)) (sym _ _ yu)

/-- First recover the motion. The unit-column condition is used
    only afterwards in the argument for the cycle and geometry. -/
theorem spin_recover (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) : DirectionTests Q e := by
  obtain ⟨sym,loop,col,roots,f,ff,fe,eq,total⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨rot,across⟩ := spin_motion sym loop run ff fe eq total
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit

#print axioms spin_motion
#print axioms spin_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
