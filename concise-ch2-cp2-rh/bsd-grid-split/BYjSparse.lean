import BPgPrime
import BSzAdjacent
import BSzCover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k : X}

/-- At a prime the only proper divisor is the unit, whose own proper
    scan is empty. Apply the existing sparse cover at this first step. -/
theorem byj_sparse (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n u v, rc_count Q e o n → Within Q e o b n →
      BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n u →
      am_mul Q e o k u v → Within Q e o v n := by
  have src := bfs_keep w (ba_ones w) (bpg_prime w)
  have data := bin_data w (ba_ones w)
  have out := bsz_keep w data (ba_ones w)
  have start : BInStack Q e o (BAOnes Q e) o (BAOnes Q e) := bin_begin am_refl
  obtain ⟨b,hb,small⟩ := bsz_cover_step w start (bsz_cover_first w) k hk
  refine ⟨b,hb,?_⟩
  intro n u v hn bn scan ku
  obtain ⟨x,read⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨y,kx,_⟩ := am_total w (cd_axis w hk) x
  refine within_trans w (be_mono w hk (bsz_scan_le w src out ?_ scan read) ku kx)
    (small n x y hn bn read kx)
  rintro p a d hp np (⟨prime,ae⟩|⟨_,ao⟩) pd
  · have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have unit : BInPass Q e o (BAOnes Q e) e o :=
      ⟨o,rc_null am_refl,zero,bo_start am_refl am_refl⟩
    have first : BODiv Q e o (BInPass Q e o (BAOnes Q e)) e o :=
      bo_next (rc_null am_refl) (bo_start am_refl am_refl) zero
        (.inl ⟨cd_self w (count_one w),o,unit,(rc_add_zero w am_refl).mpr am_refl⟩)
    obtain ⟨h,ph⟩ := (bin_data w data).1 p hp np
    have stop : BSzStop Q e o (BInPass Q e o (BAOnes Q e)) p :=
      ⟨h,ph,am_rev (bsz_power w data prime (rpow_zero (cd_axis w hp))
        (am_one_right w (cd_axis w hp)) first ph)⟩
    have de := (pd.resolve_right (fun miss => miss.1 stop)).2
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ae (am_rev de))⟩
  exact ⟨d,bsz_cover_pos w p d hp np pd,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩

#print axioms byj_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
