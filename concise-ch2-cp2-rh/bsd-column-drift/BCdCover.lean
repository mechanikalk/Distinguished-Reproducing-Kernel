import BCdBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B n : X}

/-- One live common multiple of the projective counts through n.
    At a new prime row the grid adds exactly one factor. -/
theorem bcd_cover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hn : rc_count Q e o n) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
      ∀ p, CountPrime Q e o p → Within Q e o p n →
        ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l := by
  refine rc_induct hn (fun i => ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
    ∀ p, CountPrime Q e o p → Within Q e o p i →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l) ?_ ?_
  · intro i io
    refine ⟨e,count_one w,am_one_live w,?_⟩
    rintro p hp ⟨k,hk,pk⟩
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl io).mp pk)).1).elim
  intro i j hi ih ij
  obtain ⟨l,hl,nl,cover⟩ := ih
  rcases (bpg_prime w).1 j (rc_succ hi ij) (roc_live w hi ij) with prime|skip
  · obtain ⟨R,⟨_,_,_,_,read,step⟩,hR,same⟩ := bu_count w hA hB prime
    have nR := roc_live w (count_read_counts w read).2.1 step
    obtain ⟨m,hm,Rl⟩ := cd_mul w hR hl
    refine ⟨m,hm,aq_live w Rl nR nl,?_⟩
    intro p hp pj N grid nN
    rcases hs_row_cases w p j with eq|ne
    · exact ⟨l,hl,am_move w Rl (same p N (am_rev eq) grid) am_refl am_refl⟩
    exact cd_trans w (cover p hp (bqh_back w ij pj ne) N grid nN)
      ⟨R,hR,aq_comm w Rl (cd_axis w hl)⟩
  refine ⟨l,hl,nl,?_⟩
  intro p hp pj
  exact cover p hp (bqh_back w ij pj (fun eq => skip (bpg_move w hp eq)))

#print axioms bcd_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
