import OPQuinObstruction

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

/-- Fifteen would force five into the unit class modulo three. -/
theorem op_quin_exclude {F U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (fifteen : am_mul Q e o t F U)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (na : am_mul Q e o U a u) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have df : ¬ CountDvd Q e o d F := by
    intro div
    have dl : CountDvd Q e o d l := ⟨d,hd,op_four w two three four⟩
    obtain ⟨x,hx,dx⟩ := cd_diff w hd one dl div five
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hx dx).1)
  obtain ⟨ft,fe⟩ := op_quin_class_five w two three four five
  have hf := op_five_prime w two three four five
  have ht := count_prime_three w two three
  obtain ⟨q,hq,qf,qe⟩ := op_quin_obstruction w two three four hf.1 df
    (op_distinct_free w hf ht ft) fifteen read odd perfect hp pow pa base am free na
  obtain ⟨x,hx,qx⟩ := qf
  have xe := (hf.2.2.2 q x hq.1 hx qx).resolve_left hq.2.2.1
  have fq := am_congr w qx (am_one_right w (cd_axis w hq.1)) am_refl xe
  exact fe (residue_trans w ht.1 (residue_of_row w ht.1 ht.2.1 hf.1 fq) qe)

#print axioms op_quin_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
