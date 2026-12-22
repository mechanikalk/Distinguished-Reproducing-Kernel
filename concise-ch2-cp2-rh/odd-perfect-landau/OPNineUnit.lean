import OPNineCompare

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

/-- A prime reading cannot send its base back to p+1.
    Its entire power must therefore lie in the multiplier. -/
theorem op_nine_unit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (bp : SameRow Q b p) (pe : IntrinsicSum Q p e q)
    (hv : rc_count Q e o v) (qv : am_mul Q e o q v z)
    (az : CountDvd Q e o a z) : CountDvd Q e o a v := by
  refine op_power_cancel w hr pow (rc_succ hp.1 pe) hv ?_ qv az
  intro rq
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have dl := residue_gap_dvd w (rc_succ (count_one w) two) hl (an_swap w le)
    (residue_symm (op_odd w two hr.1 odd))
  have el := op_mixed_pred w two hr hl le dl
  obtain ⟨x,_,lb⟩ := cd_mul w hl hb
  obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
  have pb := am_move w (am_one_right w (cd_axis w hp.1)) am_refl am_refl (am_rev bp)
  exact read_no_back w el (op_donor_back w hr ha hb (count_one w) hp pb pe rq le lb ra
    (op_geometric w hr pow power le ra lb))

#print axioms op_nine_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
