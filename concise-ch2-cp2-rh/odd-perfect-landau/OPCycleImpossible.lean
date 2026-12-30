import OPOrbitRepeat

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

/-- The two exact contributions would both have to come
    from the same prime, three. This excludes the cycle. -/
theorem op_cycle_impossible (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x c u) (ua : SameRow Q u a)
    (pe : IntrinsicSum Q p e n) (xx : IntrinsicSum Q x x n)
    (odd : ¬ CountDvd Q e o d x) : False := by
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total l e
  have tf := az_rotate w four two five
  have lf : Smaller Q e o l f' := ⟨e,count_one w,am_one_live w,five⟩
  have only : ∀ q, OPExactAt Q e o r x q → SameRow Q q t := by
    intro q block
    have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq block.2.1)
    have ql := op_orbit_repeat w two three four hr rd pow first hp bp second ua pe xx block
    exact (op_odd_prime_gap w two three tf block.1 oq).2.resolve_right
      (fun fq => read_no_back w lf (within_trans w fq ql))
  obtain ⟨q,z,left,right,diff⟩ := op_cycle_two w two hr rd pow first hp bp second ua pe xx odd
  exact diff (am_trans (only q left) (am_rev (only z right)))

#print axioms op_cycle_impossible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
