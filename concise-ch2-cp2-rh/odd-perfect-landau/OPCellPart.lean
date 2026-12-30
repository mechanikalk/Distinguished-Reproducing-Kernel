import OPCellWindow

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

variable {G : X → X → Prop} {L W : X}

/-- At a first mark, each prime power lies within the mark.
    A power supported on the mark itself misses the cofactor.
    All other powers divide that cofactor. -/
theorem op_cell_part (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q n) (qp : Within Q e o q p) (miss : ¬ CountDvd Q e o p q)
    (hr : CountPrime Q e o r) (rb : rpow_at Q e o r i b)
    (bn : CountDvd Q e o b n) : Within Q e o b p := by
  have hb := op_period_power_count w hr.1 rb
  rcases cd_decide w hr.1 hp.1 with ⟨j,hj,rj⟩|rp
  · have je := (hp.2.2.2 r j hr.1 hj rj).resolve_left hr.2.2.1
    have pr := am_congr w rj (am_one_right w (cd_axis w hr.1)) am_refl je
    have rq : ¬ CountDvd Q e o r q := fun hit => miss (cd_move w hit (am_rev pr) am_refl)
    exact divisor_within w hb hp.2.1
      (op_power_cancel w hr rb hq hp.1 rq (aq_comm w pq (cd_axis w hq)) bn)
  exact within_trans w (divisor_within w hb nq (op_power_cancel w hr rb hp.1 hq rp pq bn)) qp

/-- The common exponent is positive, so a hit by the power
    also contains the original base. -/
theorem op_cell_base (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q z o)
    (pow : rpow_at Q e o n z y) : CountDvd Q e o n y := by
  obtain ⟨j,hj,je⟩ := (rc_cases (rpow_count pow)).resolve_left nz
  obtain ⟨v,_,nj,_⟩ := rpow_total w (cd_axis w hn) hj
  exact ⟨v,op_period_power_count w hn nj,(rpow_step w nj je).mp pow⟩

#print axioms op_cell_part
#print axioms op_cell_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
