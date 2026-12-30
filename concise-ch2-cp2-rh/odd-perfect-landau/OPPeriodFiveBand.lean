import OPPeriodFiveAction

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

-- Adapted from the row comparison in abc/AbcBandProduct.lean over the count suppliers.
theorem op_band_remove (w : rw_marked Q e o f M D P)
    (ij : IntrinsicSum Q i e j) :
    OPResidueBand Q e o i x ↔ OPResidueBand Q e o j x ∧ ¬ SameRow Q x j := by
  constructor
  · intro band
    refine ⟨⟨band.1,band.2.1,within_trans w band.2.2 ⟨e,count_one w,ij⟩⟩,?_⟩
    intro xj
    have jx : Within Q e o j x := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev xj)⟩
    exact read_no_back w (pairing_below w ij band.2.2) jx
  rintro ⟨⟨hx,nx,g,hg,xg⟩,diff⟩
  obtain ⟨t,ht,tg⟩ := (rc_cases hg).resolve_left (fun go => diff ((rc_add_zero w go).mp xg))
  obtain ⟨u,xt⟩ := (an_group w).reversible.toProbeSum.total x t
  have ui := rc_injective w ((rc_add_step w tg xt).mp xg) ij am_refl
  exact ⟨hx,nx,t,ht,(ag_rows w am_refl am_refl ui).mp xt⟩

/-- Multiply every positive row at most h. The product avoids
    every prime above h, since each factor does. -/
theorem op_band_product (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ t, OPRowProduct Q e o (OPResidueBand Q e o h) h t ∧
      ∀ p, CountPrime Q e o p → Smaller Q e o h p → ¬ CountDvd Q e o p t := by
  refine rc_induct hh (fun i => ∃ t, OPRowProduct Q e o (OPResidueBand Q e o i) i t ∧
    ∀ p, CountPrime Q e o p → Smaller Q e o i p → ¬ CountDvd Q e o p t) ?_ ?_
  · intro i io
    refine ⟨e,?_,?_⟩
    · intro R start _
      refine start _ _ _ ?_ io am_refl
      rintro x ⟨hx,nx,g,hg,xg⟩
      exact nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl io).mp xg)).1
    rintro p hp _ ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  rintro i j hi ⟨x,old,avoid⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  have hx := (op_row_counts w old).2
  obtain ⟨y,_,jx⟩ := cd_mul w hj hx
  refine ⟨y,op_row_push hj ⟨hj,nj,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    (fun _ => op_band_remove w ij) old ij jx,?_⟩
  rintro p hp ⟨g,hg,ng,jg⟩ py
  have pj := fixed_small_nonmultiple w hp.1 hp.2.1 hj nj ⟨g,hg,ng,jg⟩
  obtain ⟨t,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have ip : Smaller Q e o i p := ⟨t,count_add w (count_one w) hg eg,
    roc_live w hg (an_swap w eg),az_rotate w ij eg jg⟩
  exact avoid p hp ip ((count_euclid w hp hj hx jx py).resolve_left pj)

#print axioms op_band_remove
#print axioms op_band_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
