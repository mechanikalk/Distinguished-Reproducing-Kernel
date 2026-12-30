import AbcResidueAction
import AbcRowProduct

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

theorem abc_band_remove (w : rw_marked Q e o f M D P)
    (ij : IntrinsicSum Q i e j) :
    AbcResidueBand Q e o i x ↔ AbcResidueBand Q e o j x ∧ ¬ SameRow Q x j := by
  constructor
  · intro band
    refine ⟨⟨band.1,band.2.1,within_trans w band.2.2 ⟨e,count_one w,ij⟩⟩,?_⟩
    intro xj
    have jx : Within Q e o j x := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev xj)⟩
    exact read_no_back w (abc_residue_band_small w ij band) jx
  rintro ⟨⟨hx,nx,g,hg,xg⟩,diff⟩
  obtain ⟨t,ht,tg⟩ := (rc_cases hg).resolve_left (fun go => diff ((rc_add_zero w go).mp xg))
  obtain ⟨u,xt⟩ := (an_group w).reversible.toProbeSum.total x t
  have ui := rc_injective w ((rc_add_step w tg xt).mp xg) ij am_refl
  exact ⟨hx,nx,t,ht,(ag_rows w am_refl am_refl ui).mp xt⟩

/-- Multiply every positive row at most h. The product avoids
    every prime above h, since each factor does. -/
theorem abc_band_product (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ t, AbcRowProduct Q e o (AbcResidueBand Q e o h) h t ∧
      ∀ p, CountPrime Q e o p → Smaller Q e o h p → ¬ CountDvd Q e o p t := by
  refine rc_induct hh (fun i => ∃ t, AbcRowProduct Q e o (AbcResidueBand Q e o i) i t ∧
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
  have hx := (abc_row_counts w old).2
  obtain ⟨y,_,jx⟩ := cd_mul w hj hx
  refine ⟨y,abc_row_push hj ⟨hj,nj,abc_within_self w j⟩
    (fun _ => abc_band_remove w ij) old ij jx,?_⟩
  rintro p hp ⟨g,hg,ng,jg⟩ py
  have pj := fixed_small_nonmultiple w hp.1 hp.2.1 hj nj ⟨g,hg,ng,jg⟩
  obtain ⟨t,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have ip : Smaller Q e o i p := ⟨t,count_add w (count_one w) hg eg,
    abc_add_live w (count_one w) hg (am_one_live w) eg,az_rotate w ij eg jg⟩
  exact avoid p hp ip ((count_euclid w hp hj hx jx py).resolve_left pj)

#print axioms abc_band_remove
#print axioms abc_band_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
