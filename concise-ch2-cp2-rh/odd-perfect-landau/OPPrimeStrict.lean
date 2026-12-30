import OPCycleImpossible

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

/-- An odd endpoint with a distinguished prime has no cycle of
    the three specified divisor readings. No perfection premise
    is required for this direction. -/
theorem op_no_cycle (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (odd : ¬ CountDvd Q e o d n) (hp : CountPrime Q e o p) :
    ¬ OPDivisorCycle Q e o n p := by
  rintro ⟨r,k,y,h,g,x,j,u,q,m,hr,pow,first,gp,second,uy,pe,xx,yx,pm⟩
  have hy := (count_read_counts w first.2).1
  have hx := (count_read_counts w second.2).1
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ye := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    exact hp.2.2.1 (am_trans (am_rev gp) (divisor_read_unique w first (readings_unit w).1 ye).2)
  have ry := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
  have rn := cd_trans w (cd_trans w ry ⟨x,hx,yx⟩)
    ⟨p,hp.1,aq_comm w pm (cd_axis w (count_mul w hy hx yx))⟩
  have rd : ¬ CountDvd Q e o r d := by
    rintro ⟨v,hv,rv⟩
    have ve := (factor_two w hr.1 hv two rv).resolve_left hr.2.2.1
    exact odd (cd_move w rn (am_rev (am_congr w rv
      (am_one_right w (cd_axis w hr.1)) am_refl ve)) am_refl)
  exact op_cycle_impossible w two three four hr rd pow first hp gp second uy pe xx
    (fun dx => odd (cd_trans w (cd_trans w dx ⟨y,hy,aq_comm w yx (cd_axis w hx)⟩)
      ⟨p,hp.1,aq_comm w pm (cd_axis w (count_mul w hy hx yx))⟩))

/-- Every prime divisor of a positive odd perfect count
    has cube strictly smaller than twice the count. -/
theorem op_prime_strict (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) : Smaller Q e o b s :=
  (op_cycle_cases w two three four read odd perfect hp pn pp ap).resolve_right
    (op_no_cycle w two three four odd hp)

#print axioms op_no_cycle
#print axioms op_prime_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
