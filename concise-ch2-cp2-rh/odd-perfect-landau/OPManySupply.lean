import OPManyFresh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Given any positive even step F and multiplier r, every
    sufficiently long scan still supplies a mark beyond rFk
    after excluding any product through ((rFk)²)^h, 144h ≤ k. -/
theorem op_many_supply {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (eight : am_mul Q e o l d i) (scale : am_mul Q e o i u j)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k h y u v D' W E, rc_count Q e o k → Within Q e o z k →
      rc_count Q e o h → am_mul Q e o j h y → Within Q e o y k →
      am_mul Q e o F k u → am_mul Q e o r u v → am_mul Q e o v v D' →
      rpow_at Q e o D' h W → rc_count Q e o E → (¬ SameRow Q E o) → Within Q e o E W →
    ∃ j x a n p q, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      Smaller Q e o v p ∧ Within Q e o p D' ∧ rc_count Q e o q ∧
      am_mul Q e o p q n ∧ (¬ CountDvd Q e o p E) ∧
      ∃ y, am_mul Q e o r q y ∧ Within Q e o y x := by
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  obtain ⟨m,hm,rf⟩ := cd_mul w hr hf
  obtain ⟨z,hz,nz,all⟩ := op_many_uniform w two three four six eighteen eight scale hm (aq_live w rf nr nf)
  refine ⟨z,hz,nz,?_⟩
  intro k h y u v D' W E hk low hh jh yk fk ru vv pw hE nE ew
  obtain ⟨a,ha,dk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨B,fac⟩ := op_fact_exists w ha
  exact op_many_fresh w two three hg ng dg hr nr dr hk dk fac fk ru vv hE nE
    (all k a B h y v D' W E hk low dk fac hh jh yk (am_compose w rf fk ru) vv pw hE ew)

#print axioms op_many_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
