import OPSeptSplit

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

/-- If a prime divides the whole reading, repeating the scan
    that many times gives a return modulo their product. The
    initial base need not itself be one modulo that prime. -/
theorem op_sept_repeat {S : X} (w : rw_marked Q e o f M D P)
    (hS : CountPrime Q e o S) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (sb : am_mul Q e o S b z)
    (hit : CountDvd Q e o S b) (ke : IntrinsicSum Q k e j) (sj : am_mul Q e o S j l) :
    ∃ r x, rpow_at Q e o p l r ∧ IntrinsicSum Q e x r ∧ CountDvd Q e o z x := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨u,hu,ue⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨g,hg,ub⟩ := cd_mul w hu hb
  obtain ⟨v,hv,pa⟩ := cd_mul w hp.1 ha
  have gv := op_geometric w hp pow first ue pa ub
  have bg : CountDvd Q e o b g := ⟨u,hu,aq_comm w ub (cd_axis w hb)⟩
  have sg := cd_trans w hit bg
  obtain ⟨r,_,vr,_⟩ := rpow_total w (cd_axis w hv) hS.1
  obtain ⟨m,_,q,x,_,_,_,hm,gm,sl,gq,ex,_⟩ := op_return_triangle w hS hg sg (an_swap w gv) vr
  have sq := cd_add w (cd_self w hS.1) (cd_trans w sg ⟨m,hm,gm⟩) sl
  have hq := count_add w hS.1 (count_mul w hg hm gm) sl
  exact ⟨r,x,op_iterated_power w (rpow_succ pow ke pa) vr (aq_comm w sj (cd_axis w (rc_succ
    (rpow_count pow) ke))),ex,op_pair_dvd w hS.1 hq bg sq (aq_comm w sb (cd_axis w hb)) gq⟩

#print axioms op_sept_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
