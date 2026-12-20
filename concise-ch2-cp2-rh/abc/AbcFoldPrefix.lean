import AbcLiftLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h : X}

/-- The prime divisors of B are exactly the primes through h.
    This specifies their support and leaves their multiplicities free. -/
def AbcFoldPrefix (Q : X → X → Prop) (e o h B : X) : Prop :=
  rc_count Q e o B ∧ (¬ SameRow Q B o) ∧
    ∀ p, CountPrime Q e o p → (CountDvd Q e o p B ↔ Within Q e o p h)

/-- Start with the unit and multiply by each successive count.
    Any prime introduced at a step divides the new factor. -/
theorem abc_fold_prefix (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ B, AbcFoldPrefix Q e o h B := by
  refine rc_induct hh (fun i => ∃ B, AbcFoldPrefix Q e o i B) ?_ ?_
  · intro i io
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro p hp
    constructor
    · rintro ⟨u,hu,pu⟩
      exact (hp.2.2.1 (factor_one w hp.1 hu pu).1).elim
    rintro ⟨g,hg,pg⟩
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl io).mp pg)).1).elim
  rintro i j hi ⟨A,hA,nA,prev⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨B,hB,jA⟩ := cd_mul w hj hA
  refine ⟨B,hB,aq_live w jA nj nA,?_⟩
  intro p hp
  constructor
  · intro pB
    rcases count_euclid w hp hj hA jA pB with pj|pA
    · exact divisor_within w hp.1 nj pj
    exact within_trans w ((prev p hp).mp pA) ⟨e,count_one w,ij⟩
  intro pj
  rcases odd_upper w ij pj with pi|same
  · exact cd_trans w ((prev p hp).mpr pi) ⟨j,hj,aq_comm w jA (cd_axis w hA)⟩
  exact cd_move w ⟨A,hA,jA⟩ (am_rev same) am_refl

#print axioms AbcFoldPrefix
#print axioms abc_fold_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
