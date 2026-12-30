import OPQuinExclude

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At input four the divisor test stops before five, the least
    possible nonunit divisor of an even input's norm. -/
theorem op_quin_seventeen {F X' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (ll : am_mul Q e o l l u) (plus : IntrinsicSum Q u e X') : CountPrime Q e o X' := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have dl : CountDvd Q e o d l := ⟨d,hd,op_four w two three four⟩
  apply (op_sieve w hl (roc_live w ht four) ll plus).mpr
  intro p hp pl px
  have fp := op_projector_cofactor w two three four five hl dl ll plus hp.1 px hp.2.2.1
  exact read_no_back w ⟨e,one,am_one_live w,five⟩ (within_trans w fp pl)

#print axioms op_quin_seventeen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
