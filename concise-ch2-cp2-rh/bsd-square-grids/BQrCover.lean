import BFsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r : X}

/-- Multiplying the positive counts through r covers every such
    count and introduces no prime above r. -/
theorem bqr_cover (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o r t ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p t → Within Q e o p r := by
  refine rc_induct hr (fun i => ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
    BACovers Q e o i t ∧ ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      Within Q e o p i) ?_ ?_
  · intro i io
    refine ⟨e,count_one w,am_one_live w,?_,?_⟩
    · rintro d hd nd ⟨v,hv,dv⟩
      exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl io).mp dv)).1).elim
    rintro p hp ⟨k,hk,pk⟩
    exact (hp.2.2.1 (factor_one w hp.1 hk pk).1).elim
  rintro i j hi ⟨t,ht,nt,cover,bound⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨u,hu,jt⟩ := cd_mul w hj ht
  refine ⟨u,hu,aq_live w jt nj nt,?_,?_⟩
  · intro d hd nd dj
    rcases hs_row_cases w d j with eq|ne
    · exact ⟨t,ht,am_move w jt (am_rev eq) am_refl am_refl⟩
    exact cd_trans w (cover d hd nd (bqh_back w ij dj ne)) ⟨j,hj,aq_comm w jt (cd_axis w ht)⟩
  intro p hp pu
  rcases count_euclid w hp hj ht jt pu with pj|pt
  · exact divisor_within w hp.1 nj pj
  exact within_trans w (bound p hp pt) ⟨e,count_one w,ij⟩

#print axioms bqr_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
