import AbcStage
import AbcEstimateProduct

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

variable {E N H : X}

/-- One multiplier for the individual new factors, fixed before i. -/
def AbcFreshBound (Q : X → X → Prop) (e o d N : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ i t r, AbcFresh Q e o d N i t → AbcRadical Q e o t r → AbcEstimate Q e o t r k H

/-- Restrict the ordinary estimate to heights N^(d^i) and first leg one.
    No conditions on a decomposition of the predecessor. -/
def AbcChainBound (Q : X → X → Prop) (e o d N : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ i u b c n r, rpow_at Q e o d i u → rpow_at Q e o N u c →
        AbcPoint Q e o e b c n r → AbcEstimate Q e o c r k H

/-- Multiply at one fixed exponent, retaining the exact cost H^i. -/
theorem abc_stage_estimate (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m)
    (hk : rc_count Q e o k) (hH : rc_count Q e o H)
    (each : ∀ i t r, AbcFresh Q e o d N i t → AbcRadical Q e o t r → AbcEstimate Q e o t r k H)
    (hi : rc_count Q e o i) :
    ∀ u b c v s, AbcStage Q e o d h E N i u b c v s →
      ∃ A, rpow_at Q e o H i A ∧ AbcEstimate Q e o v s k A := by
  refine rc_induct hi (fun i => ∀ u b c v s, AbcStage Q e o d h E N i u b c v s →
    ∃ A, rpow_at Q e o H i A ∧ AbcEstimate Q e o v s k A) ?_ ?_
  · intro i io u b c v s stage
    obtain ⟨ve,se⟩ := abc_stage_start w base io stage
    exact ⟨e,rpow_null (cd_axis w hH) io am_refl,
      abc_estimate_move w (abc_estimate_unit w hk) (am_rev ve) (am_rev se) am_refl⟩
  intro i j hi prev ij U B C V S next
  obtain ⟨u,b,c,v,s,stage⟩ := abc_stage_exists w base hi
  obtain ⟨t,r,fresh,_,_,_,_,_,vt,rad,sr,_,_⟩ := abc_stage_step w base stage ij next
  obtain ⟨A,HA,bound⟩ := prev u b c v s stage
  have hA := abc_power_count w hH HA
  obtain ⟨T,_,AH⟩ := cd_mul w hA hH
  exact ⟨T,rpow_succ HA ij (aq_comm w AH (cd_axis w hH)),
    abc_estimate_product w stage.1.2.2.1 fresh.1 stage.2.2.1.1 rad.1 hA hH
      vt sr AH bound (each i t r fresh rad)⟩

/-- A single radical pays for all i factors of H. Both estimates that
    consume an extra power use a multiplier fixed independently of i. -/
theorem abc_fresh_to_chain (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m)
    (all : AbcFreshBound Q e o d N) : AbcChainBound Q e o d N := by
  intro k hk nk
  obtain ⟨two,three,dd,dh,tt,dt⟩ := (show AbcChainBase Q e o d a h E N m from base)
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hE := count_mul w hd (count_mul w hd hd dd) dh
  have nE := aq_live w dh nd (aq_live w dd nd nd)
  obtain ⟨K,kK⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨L,KL⟩ := (an_group w).reversible.toProbeSum.total K K
  have hK := count_add w hk hk kK
  have hL := count_add w hK hK KL
  obtain ⟨H,hH,nH,each⟩ := all L hL (abc_add_live w hK hK (abc_add_live w hk hk nk kK) KL)
  obtain ⟨B,hB,nB,cost⟩ := abc_index_cost w hH nH (count_one w)
  obtain ⟨C,hC,nC,transfer⟩ := abc_odd_transfer (N := N) w two hE nE hk kK
  obtain ⟨T,hT,CB⟩ := cd_mul w hC hB
  refine ⟨T,hT,aq_live w CB nC nB,?_⟩
  intro i U b' c' n' r' dU nC' point'
  have hi := rpow_count dU
  obtain ⟨u,b,c,v,s,stage⟩ := abc_stage_exists w base hi
  obtain ⟨A,HA,large⟩ := abc_stage_estimate w base hL hH each hi u b c v s stage
  obtain ⟨part,_,vs,j,len,ij⟩ := stage
  have hv := part.2.2.1
  have nv := part.2.2.2.1
  have ns := ((abc_radical_iff w hv nv).mp vs).2.1
  have hA := abc_power_count w hH HA
  obtain ⟨y,_,Bs⟩ := cd_mul w hB vs.1
  have Ay := cost v s j i A A y hv nv vs len ij HA (rpow_one w (cd_axis w hA)) Bs
  have small := abc_spend_one w hv nv vs.1 ns hB nB (count_one w) (am_one_live w)
    hA Bs Ay (am_one_right w (cd_axis w hA)) (am_one_right w (cd_axis w hB)) KL large
  obtain ⟨n,r,point,sr,_⟩ := abc_odd_point w two three dd dh tt dt part vs
  have main := transfer i u b c v s j n r part vs len ij point sr B T hB nB CB small
  have cc := rpow_congr w part.2.1 nC' am_refl (rpow_unique w part.1 dU)
  have bb := rc_injective w (an_swap w point.2.2.2.2.2.1) (an_swap w point'.2.2.2.2.2.1) cc
  exact abc_estimate_move w main cc (abc_point_unique w point point' am_refl bb).2.2 am_refl

#print axioms AbcFreshBound
#print axioms AbcChainBound
#print axioms abc_stage_estimate
#print axioms abc_fresh_to_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
