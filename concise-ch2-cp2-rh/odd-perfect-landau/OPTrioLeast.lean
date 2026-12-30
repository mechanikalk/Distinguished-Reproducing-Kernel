import OPTrioLift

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

/-- Delete a least factor. With at least two rows, the remaining
    product is an odd nonunit with a root of its own. No remaining
    row represents the deleted prime, so both parts are coprime. -/
theorem op_trio_least {S B : X → Prop} {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B H m)
    (all : ∀ c, B c → OPContactFactor Q e o d b S c) (dh : Within Q e o d H) :
    ∃ c h u, B c ∧ (∀ r, B r → Within Q e o c r) ∧
      rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ (¬ SameRow Q h e) ∧
      (¬ CountDvd Q e o d h) ∧ OPForkRoot Q e o h u ∧
      am_mul Q e o h c m ∧ CountCoprime Q e o h c := by
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,di⟩ := dh
  obtain ⟨j,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have hj := rc_succ hi ie
  have je := bezout_translate w two ie (an_swap w di)
  obtain ⟨c,bc,low⟩ := op_fork_first w prod (fun r br => (all r br).1.1) (roc_live w hj je)
  have hc := (all c bc).1
  obtain ⟨R,k,h,drop,rest,ke,ch⟩ := op_row_strip w prod bc hc.1
  have rows := op_fork_row_move w rest (rc_injective w ke je am_refl)
  have sub : ∀ r, R r → OPContactFactor Q e o d b S r :=
    fun r rr => all r ((drop r).mp rr).1
  have hh := (op_row_counts w rows).2
  have nh := op_delete_live w rows (fun r rr => (sub r rr).1.2.1)
  have miss := op_crowd_miss w rows hc (fun r rr => ⟨(sub r rr).1,((drop r).mp rr).2⟩)
  have cop := op_image_coprime w hc.1 ((count_image_prime w hc.1 hc.2.1).mp hc) miss
  obtain ⟨x,_,prev,_⟩ := rpow_total w (cd_axis w hd) hi
  obtain ⟨y,_,pow,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨ne,odd,_,_,roots,_⟩ := op_fork_factors w two rows sub ie hi pow prev
  obtain ⟨u,root⟩ := op_crowd_row roots (op_pow_live w (roc_live w (count_one w) two) pow)
  exact ⟨c,h,u,bc,low,hh,nh,ne,odd,root,aq_comm w ch (cd_axis w hh),cop⟩

#print axioms op_trio_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
