import OPSingleCube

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

/-- At an odd perfect endpoint each prime cube lies strictly
    below the endpoint itself. -/
theorem op_prime_below (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) :
    Smaller Q e o b n := by
  have hn := (count_read_counts w read.2).1
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,_,aa⟩ := cd_mul w ha ha
    have drop := op_power_square_limit w two three four read odd perfect hp pow an aa
    have na := aq_live w pp hp.2.1 hp.2.1
    have bh := divisor_within w hb (aq_live w aa na na) ⟨p,hp.1,am_compose w ap pp aa⟩
    exact (op_bound w hn hb).resolve_left fun nb => read_no_back w drop (within_trans w nb bh)
  exact op_growth_three_scale w hp.1 hp.2.1
    (op_single_cube w two three four read odd perfect hp hm pm free pp)
    (aq_comm w ap (cd_axis w hp.1)) pm

#print axioms op_prime_below
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
