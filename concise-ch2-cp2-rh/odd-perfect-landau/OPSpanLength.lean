import OPSpanSplit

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

/-- The length is twice an odd count whenever the sum has
    exactly one factor of two. -/
theorem op_span_length {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a c b)
    (ke : IntrinsicSum Q k e L) (db : CountDvd Q e o d b) (miss : ¬ CountDvd Q e o l b) :
    CongruentCount Q e o l p e ∧ ∃ J, rc_count Q e o J ∧ (¬ SameRow Q J o) ∧
      (¬ CountDvd Q e o d J) ∧ IntrinsicSum Q J J L := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have pe := (op_both_classes w two three four hp op' pow first db miss).1
  have ok := (op_power_parity w two hp op' pow first).mp db
  have ld := residue_add_right w hd nd (op_odd w two (rpow_count pow) ok) (count_one w) ke two
  obtain ⟨J,hJ,dj⟩ := residue_dvd_transport w hd (residue_symm ld) (cd_self w hd)
  have nJ : ¬ SameRow Q J o := fun jo => roc_live w (rpow_count pow) ke ((am_zero w dj).mpr (.inr jo))
  have bl := op_power_residue w hp pow first hl (roc_live w ht four) pe ke
  refine ⟨pe,J,hJ,nJ,?_,(ri_double w two).mp dj⟩
  rintro ⟨v,hv,dv⟩
  exact miss (residue_dvd_transport w hl (residue_symm bl)
    ⟨v,hv,am_compose w (op_four w two three four) dv dj⟩)

#print axioms op_span_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
