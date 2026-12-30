import OPQuintCycle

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

/-- In the branch with prime reading and A dividing v, the
    complementary multiplier is at least seven copies of A. -/
theorem op_quint_min {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (second : DivisorRead Q e o x j u) (uv : SameRow Q u v)
    (pe : IntrinsicSum Q p e q) (hy : rc_count Q e o y) (dy : am_mul Q e o d y q)
    (hv : rc_count Q e o v) (yv : am_mul Q e o y v m) (ax : am_mul Q e o a x m)
    (odd : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o r x)
    (av : CountDvd Q e o a v) (fa : am_mul Q e o F a c)
    (aa : IntrinsicSum Q a a i) (ci : IntrinsicSum Q c i z) : Within Q e o z v := by
  have ha := op_period_power_count w hr.1 pow
  have le := bezout_translate w two four five
  have hf := op_five_prime w two three four le
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  obtain ⟨g,hg,cg⟩ := (op_mixed_multiple w two three five ha ov av fa).resolve_right
    (op_mixed_close w two three hr rd pow power hp bp second uv pe hy dy hv yv ax odd free)
  have ng : ¬ SameRow Q g o := by
    intro go
    have fv := am_move w fa am_refl am_refl ((rc_add_zero w go).mp cg)
    obtain ⟨n,_,fy⟩ := cd_mul w hf.1 hy
    have an := op_reassociate w (aq_comm w fv (cd_axis w ha)) fy (aq_comm w yv (cd_axis w hv))
    have fx := am_move w fy am_refl am_refl ((am_cancel w power.1 an ax).mpr am_refl)
    have ox : ¬ CountDvd Q e o d x := fun dx => odd (cd_trans w dx ⟨a,ha,aq_comm w ax (cd_axis w (count_read_counts w second.2).1)⟩)
    exact op_quint_cycle w two three four le hr rd pow power hp bp hy ((ri_double w two).mp dy)
      pe fx second (am_move w fv am_refl am_refl (am_rev uv)) ox
      (fun rf => free ⟨y,hy,am_move w fx (am_rev rf) am_refl am_refl⟩)
  have ag := cd_diff w ha hg ⟨F,hf.1,aq_comm w fa (cd_axis w ha)⟩ av cg
  refine (op_shift w ci cg).mpr (op_twice w ha ng ag ?_ aa)
  intro ga
  obtain ⟨r',hr',ta⟩ := cd_mul w (rc_succ (rc_succ (count_one w) two) three) ha
  have da := (ri_double w two).mpr aa
  have ia := ad_right w (an_group w) three da am_one_left ta
  have ti := ad_right w (an_group w) five ta da fa
  have ca := (ag_rows w am_refl ga am_refl).mp cg
  exact ov ⟨r',hr',(ri_double w two).mpr (az_rotate w ti ia ca)⟩

#print axioms op_quint_min
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
