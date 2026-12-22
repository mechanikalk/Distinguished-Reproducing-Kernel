import OPSpanOdd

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

/-- The odd length J cannot be one, since the unit reading has no
    prime divisor. At length three the two square readings force
    three to divide a power of p, although p is at least five. -/
theorem op_span_five {F S J V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hS : CountPrime Q e o S) (fs : Within Q e o F S)
    (hp : CountPrime Q e o p) (fp : Within Q e o F p)
    (ss : am_mul Q e o S S r) (scan : DivisorRead Q e o r i b)
    (ph : rpow_at Q e o p h b) (hJ : rc_count Q e o J) (_nJ : ¬ SameRow Q J o)
    (odd : ¬ CountDvd Q e o d J) (re : IntrinsicSum Q j e J)
    (pj : rpow_at Q e o p j y) (first : DivisorRead Q e o y c V)
    (sv : CountDvd Q e o S V) : Within Q e o F J := by
  have one := count_one w
  have ht := count_prime_three w two three
  have hF := rc_succ (rc_succ ht.1 four) five
  have td := az_rotate w four two five
  refine (op_mixed_multiple w two three td one odd ⟨J,hJ,am_one_left⟩
    (am_one_right w (cd_axis w hF))).resolve_right ?_
  intro small
  rcases small with je|⟨u,tu,ju⟩
  · have jo := rc_injective w re ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 je
    have ye := rpow_congr w pj (rpow_zero (cd_axis w hp.1)) am_refl jo
    have ve := (divisor_read_unique w first (readings_unit w).1 ye).2
    obtain ⟨x,hx,sx⟩ := cd_move w sv am_refl ve
    exact hS.2.2.1 (factor_one w hS.1 hx sx).1
  have jt := am_trans ju (am_congr w tu (am_one_right w (cd_axis w ht.1)) am_refl am_refl)
  have sq := rpow_succ (rpow_one w (cd_axis w hS.1)) two ss
  have tf : Smaller Q e o t F := ⟨d,rc_succ one two,roc_live w one two,td⟩
  rcases op_triple_edge w two three hp pj first (rc_injective w re three jt)
    hS sv sq scan three with st|⟨_,hit⟩
  · exact read_no_back w tf (within_trans w fs ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr st⟩)
  have pt : ¬ SameRow Q p t := fun eq => read_no_back w tf
    (within_trans w fp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
  exact (multiplicity_support w ht ((multiplicity_power w hp ph t).2 pt)).mp
    (hit.mpr (cd_self w ht.1)) am_refl

#print axioms op_span_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
