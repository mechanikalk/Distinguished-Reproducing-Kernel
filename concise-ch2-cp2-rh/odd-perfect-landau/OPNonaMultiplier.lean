import OPNonaMiss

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

/-- The multiplier of a nonunit full power exceeds nine. -/
theorem op_nona_multiplier {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Smaller Q e o N v := by
  have ht := count_prime_three w two three
  have hd := rc_succ (count_one w) two
  obtain ⟨S,seven⟩ := (an_group w).reversible.toProbeSum.total t l
  obtain ⟨E,_,dl⟩ := cd_mul w hd (rc_succ ht.1 four)
  have step := bezout_translate w four (an_swap w seven) ((ri_double w two).mp dl)
  obtain ⟨i,hi,ni⟩ := op_sept_nine w two three four five seven step (op_nona_eight w two three four tt dl)
    read odd perfect hp pow pa base am free hv av
  refine ⟨i,hi,?_,ni⟩
  intro io
  have nv := (rc_add_zero w io).mp ni
  exact op_nona_miss w two three four five tt read odd perfect hp pow pa base am free
    (am_move w (aq_comm w av (cd_axis w hv)) (am_rev nv) am_refl am_refl)

#print axioms op_nona_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
