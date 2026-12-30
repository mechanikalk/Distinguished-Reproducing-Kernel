import OPGridCancel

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

/-- Each step after b multiplies by at least b. The empty product
    agrees with the zeroth power even when the starting row is zero. -/
theorem op_grid_tail_bound (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (pow : rpow_at Q e o b t y)
    (trail : OPTrail Q e o b t u) : Within Q e o y u := by
  refine rpow_induct pow (fun i x => ∀ u, OPTrail Q e o b i u → Within Q e o x u)
    ?_ ?_ u trail
  · intro i x io xe u start
    have xu := am_trans xe (am_rev (op_trail_zero w start io))
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xu⟩
  intro i j x y old ih ij bx u full
  obtain ⟨k,bj⟩ := (an_group w).reversible.toProbeSum.total b j
  obtain ⟨v,prev,kv⟩ := op_trail_strip w (rpow_count old) ij full bj
  exact op_mul_limits w (count_add w hb full.1 bj) (op_period_power_count w hb old)
    ⟨j,full.1,bj⟩ (ih v prev) bx kv

/-- The product through b + t contains the entire tail after b. -/
theorem op_grid_tail (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (bt : IntrinsicSum Q b t k)
    (fact : OPFact Q e o k a) (pow : rpow_at Q e o b t y) : Within Q e o y a := by
  obtain ⟨u,trail⟩ := op_trail_exists w hb (rpow_count pow)
  have bound := op_grid_tail_bound w hb pow trail
  obtain ⟨_,hu,s,v,l,start,bl,stop,su⟩ := trail
  have va := op_fact_unique w stop fact ((an_group w).single bl bt)
  have us := aq_comm w su (cd_axis w hu)
  exact within_trans w bound (divisor_within w hu (op_band_all w fact).1
    ⟨s,(op_row_counts w start).2,am_move w us am_refl am_refl va⟩)

#print axioms op_grid_tail_bound
#print axioms op_grid_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
