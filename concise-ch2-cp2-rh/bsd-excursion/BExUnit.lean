import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d n s v : X}

/-- At every positive endpoint the stopped ones have accumulated
    exactly one unit. The same statement holds with a divisor filter,
    since its first row is always included. -/
theorem bex_unit_scan (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BOScan Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) d n e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  refine rc_induct hn (fun b => ¬ SameRow Q b o →
    BOScan Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) d b e)
    (fun _ bo nb => (nb bo).elim) ?_ nn
  intro a b ha ih ab nb
  rcases hs_row_cases w a o with ao|na
  · have eb := (rc_add_zero w ao).mp (an_swap w ab)
    have hit := cd_move w (show CountDvd Q e o e d from ⟨d,hd,am_one_left⟩) eb am_refl
    have stop : BSzStop Q e o (BAOnes Q e) b :=
      ⟨o,⟨a,ha,ab,bo_start ao am_refl⟩,am_refl⟩
    exact bo_next ha (bo_start ao am_refl) ab (.inl ⟨hit,e,.inl ⟨stop,am_refl⟩,zero.1⟩)
  refine bo_next ha (ih na) ab ?_
  have hb := rc_succ ha ab
  rcases cd_decide w hb hd with hit|miss
  · have more : ¬ BSzStop Q e o (BAOnes Q e) b :=
      fun stop => na (rc_injective w ab zero.1 (bsz_first w hb nb stop))
    exact .inl ⟨hit,o,.inr ⟨more,am_refl⟩,zero.2⟩
  exact .inr ⟨miss,am_refl⟩

/-- The double total of the unit contribution is the endpoint. -/
theorem bex_unit (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    BOTotal Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) n n := by
  refine rc_induct hn (fun b =>
    BOTotal Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) b b)
    (fun _ bo => bo_start bo bo) ?_
  intro a b ha ih ab
  have hb := rc_succ ha ab
  exact bo_next ha ih ab (.inl ⟨cd_zero w hb am_refl,e,
    bex_unit_scan w (rc_null am_refl) hb (roc_live w ha ab),ab⟩)

/-- After one full divisor pass every positive row contributes one,
    giving twice the double total equal to n²+n. -/
theorem bex_div_unit (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (sq : am_mul Q e o n n s)
    (read : BOTotal Q e o (BODiv Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e))) n v) :
    ∃ b, IntrinsicSum Q v v b ∧ IntrinsicSum Q s n b := by
  have data := bo_repeat_data w (bsz_keep w (ba_ones w) (ba_ones w))
  have same : BOAgree Q e o (BODiv Q e o (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)))
      (BAOnes Q e) := by
    intro i x y hi ni ix ye
    exact am_trans (data.2.2 i i x e hi ni am_refl ix (bex_unit_scan w hi hi ni)) (am_rev ye)
  have ones := bo_sum_data w (ba_ones w)
  obtain ⟨u,total⟩ := bo_exists w ones (rc_null am_refl) hn
  have vu := bo_forward w ones ((bo_sum_iff w data (ba_ones w)).mpr same) read total
  obtain ⟨b,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  exact ⟨b,vv,ba_triangle_double w sq (ba_fold_move w total (am_rev vu)) vv⟩

#print axioms bex_unit_scan
#print axioms bex_unit
#print axioms bex_div_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
