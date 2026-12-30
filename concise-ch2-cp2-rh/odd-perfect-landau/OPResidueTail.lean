import OPRoughFar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Every common divisor of a power of two and an odd length is
    itself a power of two. A positive exponent would make the length even. -/
theorem op_residue_tail_coprime {Z L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dt : rpow_at Q e o d t Z)
    (dk : CountDvd Q e o d k) (ke : IntrinsicSum Q k e L) :
    CountCoprime Q e o Z L := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  intro c hc cz cl
  obtain ⟨g,dg⟩ := op_local_factor w pd dt hc cz
  rcases rc_cases (rpow_count dg) with go|⟨j,hj,je⟩
  · exact rpow_congr w dg (rpow_zero (cd_axis w hd)) am_refl go
  obtain ⟨u,_,dj,_⟩ := rpow_total w (cd_axis w hd) hj
  have dc : CountDvd Q e o d c := ⟨u,op_period_power_count w hd dj,(rpow_step w dj je).mp dg⟩
  obtain ⟨x,hx,dx⟩ := cd_diff w hd (count_one w) dk (cd_trans w dc cl) ke
  exact (pd.2.2.1 (factor_one w hd hx dx).1).elim

/-- If r divides the reading at q^k for even k, the power a = q^k
    returns to one modulo r at every h with 2^t h = r−1. Indeed a^h
    returns both at 2^t and at k+1, which are coprime. -/
theorem op_residue_tail {Z Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (le : IntrinsicSum Q l e r) (dt : rpow_at Q e o d t Z)
    (zh : am_mul Q e o Z h l) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o q k a) (power : DivisorRead Q e o a i b)
    (dk : CountDvd Q e o d k) (rb : CountDvd Q e o r b)
    (ah : rpow_at Q e o a h Y) : CongruentCount Q e o r Y e := by
  have ha := (count_read_counts w power.2).1
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨s,_,qa⟩ := cd_mul w hq.1 ha
  have se := (op_power_hit w hq hr pow power qa ke).1.mpr (.inr rb)
  have miss : ¬ CountDvd Q e o r a := by
    intro ra
    have as' : CountDvd Q e o a s := ⟨q,hq.1,aq_comm w qa (cd_axis w ha)⟩
    obtain ⟨x,hx,rx⟩ := residue_dvd_transport w hr.1 se (cd_trans w ra as')
    exact hr.2.2.1 (factor_one w hr.1 hx rx).1
  obtain ⟨u,_,al,ue⟩ := op_local_iterate w hr.1 hr.2.1 (rpow_succ pow ke qa) se pow
  obtain ⟨v,_,yl,ve⟩ := op_local_iterate w hr.1 hr.2.1 al ue ah
  have hZ := op_period_power_count w (rc_succ (count_one w) two) dt
  obtain ⟨z,_,yz,_⟩ := rpow_total w (rpow_axis w ah) hZ
  have az := op_iterated_power w ah yz (aq_comm w zh (cd_axis w (rpow_count ah)))
  have ze := op_prime_return w hr le ha miss az
  exact op_period_consecutive w hr (op_period_power_count w ha ah) yz yl ze ve
    (op_residue_tail_coprime w two dt dk ke)

#print axioms op_residue_tail_coprime
#print axioms op_residue_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
