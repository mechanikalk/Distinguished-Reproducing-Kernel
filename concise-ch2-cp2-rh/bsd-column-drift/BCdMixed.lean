import BNpPowerRows
import BSpRough
import BFsKeep
import BKCancel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t d x y : X} {G : X → X → Prop}

/-- Off the prime powers, a change under one divisor pass requires
    two distinct prime divisors of the same retained row. -/
theorem bcd_mixed (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (left : BFsKeep Q o (fun m => ¬ BNpPower Q e o m) (BSpRough Q e o t G) d x)
    (right : BFsKeep Q o (fun m => ¬ BNpPower Q e o m)
      (BSpRough Q e o t (BODiv Q e o G)) d y)
    (diff : ¬ SameRow Q x y) :
    BSpAvoid Q e o t d ∧ ∃ p q, CountPrime Q e o p ∧ CountPrime Q e o q ∧
      ¬ SameRow Q p q ∧ CountDvd Q e o p d ∧ CountDvd Q e o q d := by
  have rows : ¬ BNpPower Q e o d ∧ BSpAvoid Q e o t d ∧ G d x ∧ BODiv Q e o G d y := by
    rcases left with ⟨nonpow,first⟩|⟨skip,xo⟩
    · have last := (right.resolve_right (fun miss => miss.1 nonpow)).2
      rcases first with ⟨no,xo⟩|⟨keep,gx⟩
      · have yo := (last.resolve_right (fun hit => no hit.1)).2
        exact (diff (am_trans xo (am_rev yo))).elim
      exact ⟨nonpow,keep,gx,(last.resolve_left (fun miss => miss.1 keep)).2⟩
    have yo := (right.resolve_left (fun hit => skip hit.1)).2
    exact (diff (am_trans xo (am_rev yo))).elim
  obtain ⟨nonpow,keep,gx,gy⟩ := rows
  have ne : ¬ SameRow Q d e := by
    intro de
    have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    have unit := bk_unit w one (bo_more (bo_begin am_refl) oe)
    have xe := data.2.2 d e x e hd nd de gx one
    have ye := (bo_repeat_data w data).2.2 d e y e hd nd de gy unit
    exact diff (am_trans xe (am_rev ye))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  obtain ⟨k,a,m,block⟩ := bx_block_exists w hd nd hp pd
  have ha := (bx_block_info w block).1
  obtain ⟨_,nk,pow,hm,pm,am⟩ := block
  have me : ¬ SameRow Q m e := by
    intro eq
    have da := am_congr w am (am_one_right w (cd_axis w ha)) am_refl eq
    exact nonpow (bnp_power_move w (am_rev da) ⟨p,k,hp,pow,nk⟩)
  obtain ⟨q,hq,qm⟩ := count_prime_factor w hm (fun mo => pm (cd_zero w hp.1 mo)) me
  exact ⟨keep,p,q,hp,hq,fun pq => pm (cd_move w qm (am_rev pq) am_refl),pd,
    cd_trans w qm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩⟩

#print axioms bcd_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
