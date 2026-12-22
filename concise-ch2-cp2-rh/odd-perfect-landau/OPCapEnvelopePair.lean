import OPCapEnvelopePower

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

/-- Both H and H·G are bounded by U=K^(T+1) when G≤K and u≤T.
    The two complementary factors then fit under v(U+1). -/
theorem op_cap_envelope_pair {K T E : X} (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (hK : rc_count Q e o K) (nK : ¬ SameRow Q K o)
    (hT : rc_count Q e o T) (te : IntrinsicSum Q T e E) :
    ∃ X', rc_count Q e o X' ∧
      ∀ u G H H' C D' Y, Within Q e o u T → rc_count Q e o u →
        rc_count Q e o G → Within Q e o G K →
        rpow_at Q e o G u H → am_mul Q e o H G H' →
        rc_count Q e o D' → am_mul Q e o C D' Y →
        (∃ i j, IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o D' j) →
        (∃ i j, IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j) →
        Within Q e o Y X' := by
  have one := count_one w
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U,_,ke,_⟩ := rpow_total w (cd_axis w hK) (rc_succ hT te)
  obtain ⟨I,ue⟩ := plus U e
  obtain ⟨A,hA,vi⟩ := cd_mul w hv (rc_succ (op_period_power_count w hK ke) ue)
  obtain ⟨X',hx,aa⟩ := cd_mul w hA hA
  refine ⟨X',hx,?_⟩
  rintro u G H H' C D' Y ut _ hG gk gu hg hd cd ⟨i,j,hi,vj,dj⟩ ⟨l,m,hl,vm,cm⟩
  have small := op_cap_envelope_power w hG hK nK gu ke gk (within_trans w ut ⟨e,one,te⟩)
  obtain ⟨r,ur⟩ := plus u e
  have re := (op_shift w (an_swap w ur) (an_swap w te)).mpr ut
  have big := op_cap_envelope_power w hG hK nK
    (rpow_succ gu ur (aq_comm w hg (cd_axis w hG))) ke gk re
  have li := (op_shift w (an_swap w hl) (an_swap w ue)).mpr big
  have ii := (op_shift w (an_swap w hi) (an_swap w ue)).mpr small
  have ca := within_trans w cm (op_within_mul w hv li vm vi)
  have da := within_trans w dj (op_within_mul w hv ii vj vi)
  exact op_mul_limits w hA hd ca da cd aa

/-- A bound on p^x gives a bound on p^k by raising the former
    to the fixed power T+1 whenever k+1 ≤ (T+1)x. -/
theorem op_cap_envelope_raise {A E T L X' Y Z : X} (w : rw_marked Q e o f M D P)
    (te : IntrinsicSum Q T e E) (yz : rpow_at Q e o Y E Z)
    (hp : CountPrime Q e o p) (pk : rpow_at Q e o p k A)
    (kl : IntrinsicSum Q k e L) (hx : rc_count Q e o x)
    (length : ∃ i j, IntrinsicSum Q T e i ∧ am_mul Q e o i x j ∧ Within Q e o L j)
    (px : rpow_at Q e o p x X') (xy : Within Q e o X' Y) : Within Q e o A Z := by
  obtain ⟨i,j,ti,ix,lj⟩ := length
  have xe := am_move w (aq_comm w ix (cd_axis w hx)) am_refl ((an_group w).single ti te) am_refl
  have hX := op_period_power_count w hp.1 px
  obtain ⟨R,_,xr,_⟩ := rpow_total w (cd_axis w hX) (rpow_count yz)
  have ar := op_cap_envelope_exp w hp.1 hp.2.1 pk (op_iterated_power w px xr xe)
    (within_trans w ⟨e,count_one w,kl⟩ lj)
  exact within_trans w ar (op_pow_base w hX xr yz xy)

#print axioms op_cap_envelope_pair
#print axioms op_cap_envelope_raise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
