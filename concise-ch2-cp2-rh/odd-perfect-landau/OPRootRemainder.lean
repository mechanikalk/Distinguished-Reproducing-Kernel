import OPPeak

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

/-- A successor through s has predecessor strictly below s. -/
theorem op_grid_pred (w : rw_marked Q e o f M D P)
    (ie : IntrinsicSum Q i e j) (js : Within Q e o j s) : Smaller Q e o i s := by
  obtain ⟨k,hk,jk⟩ := js
  obtain ⟨h,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  exact ⟨h,rc_succ hk ke,roc_live w hk ke,az_rotate w ie (an_swap w ke) jk⟩

/-- Start with totals 0,s. The first step has total s. Until
    the return at s each subsequent step multiplies the total
    by z modulo r, so no positive step through s vanishes. -/
theorem op_root_remainder (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : rc_count Q e o q) (hz : rc_count Q e o z)
    (rs : ¬ CountDvd Q e o r s) (rz : ¬ CountDvd Q e o r z)
    (qs : rpow_at Q e o q s g) (ge : CongruentCount Q e o r g e)
    (early : ∀ i a, rc_count Q e o i → (¬ SameRow Q i o) → Smaller Q e o i s →
      rpow_at Q e o q i a → ¬ CongruentCount Q e o r a e)
    (qn : rpow_at Q e o q n p) (zn : rpow_at Q e o z n b) (ns : Within Q e o n s) :
    ∃ x y, OPRootTrace Q e o q z p b s x y ∧
      (SameRow Q n o → SameRow Q x o ∧ SameRow Q y s) ∧
      ((¬ SameRow Q n o) → ¬ CountDvd Q e o r x) := by
  refine rpow_induct qn (fun i a => ∀ t, rpow_at Q e o z i t → Within Q e o i s →
    ∃ x y, OPRootTrace Q e o q z a t s x y ∧
      (SameRow Q i o → SameRow Q x o ∧ SameRow Q y s) ∧
      ((¬ SameRow Q i o) → ¬ CountDvd Q e o r x)) ?_ ?_ b zn ns
  · intro i a io ae t zi _
    exact ⟨o,s,op_root_seed w hq hz ae ((rpow_zero_iff w (cd_axis w hz) io).mp zi)
      (rpow_count qs), fun _ => ⟨am_refl,am_refl⟩, fun ni => (ni io).elim⟩
  intro i j a c qi ih ie qa t zj js
  have hi := rpow_count qi
  have ha := op_period_power_count w hq qi
  obtain ⟨u,_,zi,_⟩ := rpow_total w (cd_axis w hz) hi
  have short := op_grid_pred w ie js
  obtain ⟨d,hd,_,id'⟩ := id short
  obtain ⟨x,y,prev,zero,live⟩ := ih u zi ⟨d,hd,id'⟩
  obtain ⟨l,m,k,zx,ly,scan⟩ := op_root_trace_step w hq hz ha prev qa ((rpow_step w zi ie).mp zj)
  refine ⟨m,k,scan,fun jo => (roc_live w hi ie jo).elim,?_⟩
  intro _ rm
  rcases hs_row_cases w i o with io|ni
  · obtain ⟨xo,ys⟩ := zero io
    have lo := (am_zero w zx).mpr (.inr xo)
    exact rs (cd_move w rm am_refl (am_trans (am_rev ((rc_add_zero w lo).mp (an_swap w ly))) ys))
  obtain ⟨v,av,ve⟩ := op_period_swap w hr.1 hr.2.1 qi qs ge
  have ry := op_root_vanish w hr ha prev av ve (early i a hi ni short qi)
  have hx := (op_root_counts w ha prev).2.1
  have rl := cd_diff w hr.1 (count_mul w hz hx zx) ry rm (an_swap w ly)
  exact (count_euclid w hr hz hx zx rl).elim rz (live ni)

#print axioms op_grid_pred
#print axioms op_root_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
