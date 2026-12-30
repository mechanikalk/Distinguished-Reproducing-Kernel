import OPBatchFactor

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

/-- At every step the norm of 2gj pays for one more factor of g
    and both new factors of (2j)!. Thus g^m·(2m)! is a lower bound
    for the product of the first m norms with step 2g. -/
theorem op_batch_lower (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (da : am_mul Q e o d g a) (hm : rc_count Q e o m)
    (prod : OPBatch Q e o a o m u) (mm : IntrinsicSum Q m m n)
    (fac : OPFact Q e o n b) (pw : rpow_at Q e o g m t)
    (tb : am_mul Q e o t b v) : Within Q e o v u := by
  have ha := count_mul w (rc_succ (count_one w) two) hg da
  have plus := (an_group w).reversible.toProbeSum.total
  refine op_batch_induct prod (fun i y => rc_count Q e o i → ∀ q b' u' v',
    IntrinsicSum Q i i q → OPFact Q e o q b' → rpow_at Q e o g i u' →
    am_mul Q e o u' b' v' → Within Q e o v' y) ?_ ?_ hm n b t v mm fac pw tb
  · intro i y io ye _ q b' u' v' ii base unit mul
    have qo := am_trans (am_rev ((rc_add_zero w io).mp ii)) io
    have ue := rpow_congr w unit (rpow_zero (cd_axis w hg)) am_refl io
    have ve := am_congr w mul am_one_left ue (op_fact_zero w base qo)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ve (am_rev ye))⟩
  intro i j k x c s y z old ih ij aj ok' xx ce sy hj q b' u' v' jj full pow mul
  have hi := (op_batch_live w ha (rc_null am_refl) old).1
  obtain ⟨h,ii⟩ := plus i i
  obtain ⟨p,he⟩ := plus h e
  have ip := (rc_add_step w ij ii).mpr he
  have pe := (rc_add_step w ij (an_swap w ip)).mp jj
  have hh := count_add w hi hi ii
  have hp := rc_succ hh he
  have hq := count_add w hj hj jj
  obtain ⟨l,half,ql⟩ := op_fact_strip w hp pe full
  obtain ⟨r,prev,pr⟩ := op_fact_strip w hh he half
  obtain ⟨t',_,power,_⟩ := rpow_total w (cd_axis w hg) hi
  have ht := op_period_power_count w hg power
  obtain ⟨y',hy,tr⟩ := cd_mul w ht (op_row_counts w prev).2
  have low := ih hi h r t' y' ii prev power tr
  have kx := (rc_add_zero w am_refl).mp (an_swap w ok')
  have gq := op_reassociate w (aq_comm w da (cd_axis w hg))
    ((ri_double w two).mpr jj) (am_move w aj am_refl am_refl kx)
  have hx := count_mul w hg hq gq
  obtain ⟨r',_,xp⟩ := cd_mul w hx hp
  have rs := op_batch_factor w hg hq pe gq xp xx ce
  have step := op_batch_link w ht hp ((rpow_step w power ij).mp pow) pr ql mul gq xp tr
  exact op_mul_limits w (rc_succ (count_mul w hx hx xx) ce) hy rs low step sy

#print axioms op_batch_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
