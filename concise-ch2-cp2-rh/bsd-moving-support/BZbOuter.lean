import BZbBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a d n p u y z : X}

/-- Before p² the cofactor of each positive multiple of p misses p.
    Since p is admitted by the support, the decisions at the multiple
    and the cofactor agree. Factor out the same reading in both scans. -/
theorem bzb_outer (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (_one : G e e) (fac : BBFactors Q e o G)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u) (pu : CountDvd Q e o p u)
    (_hn : rc_count Q e o n) (pp : am_mul Q e o p p d) (high : Smaller Q e o n d)
    (pa : G p a)
    (lost : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
      (BFsKeep Q o (BFsInside Q e o u) G)) n z)
    (stride : BKAt Q e o (BFsKeep Q o (BFsInside Q e o u) G) n p y) :
    am_mul Q e o a y z := by
  have src := bfs_keep w data (bfs_inside w hu)
  have out := bfs_keep w src (bic_test w hp.1)
  have axis := am_star_axis w (whole_real w (data.2.1 p a hp.1 hp.2.1 pa))
  refine bsim_prefix (F := BOScan Q e o (BKStride Q e o
    (BFsKeep Q o (BFsInside Q e o u) G) p) o) w (bo_sum_data w out) axis ?_ stride lost
  intro i b c _ _ inside left right
  refine bsim_prefix w out axis ?_ left right
  rintro q x v _ nq qi (⟨j,hj,pj,read⟩|⟨miss,xo⟩) obs
  · have nj : ¬ SameRow Q j o := fun jo => nq ((am_zero w pj).mpr (.inr jo))
    have miss : ¬ CountDvd Q e o p j := fun hit => read_no_back w high
      (within_trans w (be_mono w hp.1 (divisor_within w hp.1 nj hit) pp pj)
        (within_trans w qi inside))
    have keep := (obs.resolve_right (fun bad => bad.1 ⟨j,hj,pj⟩)).2
    have stable := bfs_stable w hp hu pu j q hj nj pj
    rcases read with ⟨yes,jx⟩|⟨no,xo⟩
    · have qv := (keep.resolve_right (fun bad => bad.1 (stable.mp yes))).2
      exact fac p e p j q a x v hp (rpow_one w (cd_axis w hp.1)) hj miss pj pa jx qv
    have vo := (keep.resolve_left (fun hit => no (stable.mpr hit.1))).2
    exact am_move w (am_zero_right w axis) am_refl (am_rev xo) (am_rev vo)
  have vo := (obs.resolve_left (fun hit => miss hit.1)).2
  exact am_move w (am_zero_right w axis) am_refl (am_rev xo) (am_rev vo)

#print axioms bzb_outer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
