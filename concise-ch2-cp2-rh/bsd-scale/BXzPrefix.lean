import BXzBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h n p x y z : X}

/-- When the mask covers the prefix, each divisor scan in it reads one.
    Every later hit has a prime factor dividing that same mask. -/
theorem bxz_prefix_div (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (cover : BACovers Q e o n h) :
    BODiv Q e o (BUCoeff Q e o A B h) n e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  refine rc_induct hn (fun b => ¬ SameRow Q b o → Within Q e o b n →
    BOScan Q e o (BUCoeff Q e o A B h) n b e)
    (fun _ bo nb => (nb bo).elim) ?_ nn (bo_inside w)
  intro a b ha ih ab nb bn
  rcases hs_row_cases w a o with ao|na
  · have eb := (rc_add_zero w ao).mp (an_swap w ab)
    have hit := cd_move w (show CountDvd Q e o e n from ⟨n,hn,am_one_left⟩) eb am_refl
    exact bo_next ha (bo_start ao am_refl) ab
      (.inl ⟨hit,e,bu_start (am_rev eb) am_refl,zero.1⟩)
  refine bo_next ha (ih na (within_trans w ⟨e,count_one w,ab⟩ bn)) ab ?_
  have hb := rc_succ ha ab
  rcases cd_decide w hb hn with hit|miss
  · have ne : ¬ SameRow Q b e := fun be => na (rc_injective w ab zero.1 be)
    obtain ⟨q,hq,qb⟩ := count_prime_factor w hb nb ne
    obtain ⟨u,bu⟩ := (bu_data w law).1 b hb nb
    have uo := bu_omit w law hq (cd_trans w qb (cover b hb nb bn)) qb bu
    exact .inl ⟨hit,u,bu,(rc_add_zero w uo).mpr am_refl⟩
  exact .inr ⟨miss,am_refl⟩

/-- At any positive covered endpoint the doubled first-layer total is
    exactly the square plus the endpoint, strictly outside the square box. -/
theorem bxz_prefix (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (cover : BACovers Q e o n h)
    (read : BOTotal Q e o (BODiv Q e o (BUCoeff Q e o A B h)) n x)
    (xx : am_mul Q e o n n z) (two : IntrinsicSum Q e e p) (py : am_mul Q e o p x y) :
    IntrinsicSum Q z n y ∧ ¬ Box Q e o y z := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have data := bo_repeat_data w (bu_data w law)
  obtain ⟨u,tri⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) hn
  have xu : SameRow Q x u := by
    refine bk_total_prefix w (ba_ones w) ?_ read tri
    intro i a b hi ni bound ia be
    have first := bxz_prefix_div w law hi ni
      (fun d hd nd di => cover d hd nd (within_trans w di bound))
    exact am_trans (data.2.2 i i a e hi ni am_refl ia first) (am_rev be)
  have sum := ba_triangle_double w xx (ba_fold_move w tri (am_rev xu)) ((ri_double w two).mp py)
  exact ⟨sum,fun box => read_no_back w ⟨n,hn,nn,sum⟩ (bk_upper w box)⟩

#print axioms bxz_prefix_div
#print axioms bxz_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
