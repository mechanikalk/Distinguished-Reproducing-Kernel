import OPSixCompare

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

variable {l' : X}

/-- Only five copies might remain below six. That same case
    forces the base away from three and sharpens its reading. -/
theorem op_six_strict (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d l')
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q)
    (hy : rc_count Q e o y) (dy : am_mul Q e o d y q) (yv : am_mul Q e o y v m)
    (pm : am_mul Q e o p m g) (og : ¬ CountDvd Q e o d g)
    (lp : am_mul Q e o l p z) : Smaller Q e o z v := by
  have law := an_group w
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv
    ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  obtain ⟨r,t',l'',i',g',hr,rm,_,rt,rl,read,pg⟩ := op_donor w base hp ⟨v,hv,pv⟩
  obtain ⟨k,a,x',h,b,j,u,rk,pow,ax,free,power,second,_,bu⟩ := op_split_read w hr base
  have la := rpow_congr w rl pow am_refl (tally_unique w (hit_weight w r) rt rk)
  have gb := (divisor_read_unique w read power la).2
  obtain ⟨f',hf,pf⟩ := cd_move w pg am_refl gb
  have hu := (count_read_counts w second.2).2.2
  have div := op_unscale w hp.2.1 hf pf pv ⟨u,hu,bu⟩
  obtain ⟨z',mm⟩ := law.reversible.toProbeSum.total m m
  have qv := am_compose w dy yv ((ri_double w two).mpr mm)
  have ha := (count_read_counts w power.2).1
  have hx := (count_read_counts w second.2).1
  obtain ⟨n,_,fv⟩ := cd_mul w hf hv
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  have op' : ¬ CountDvd Q e o d p := fun dp => og (cd_trans w dp ⟨m,(count_read_counts w base.2).1,pm⟩)
  have ob : ¬ CountDvd Q e o d b := fun db =>
    ov (cd_trans w ((count_euclid w pd hp.1 hf pf db).resolve_left op') div)
  have or' : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  obtain ⟨a',_,fa⟩ := cd_mul w (count_add w (rc_succ hd three) hd five) ha
  have am : CountDvd Q e o a m := ⟨x',hx,ax⟩
  obtain ⟨i,_,ta⟩ := cd_mul w (rc_succ hd three) ha
  obtain ⟨n',ii⟩ := law.reversible.toProbeSum.total i i
  rcases op_six_split w two three five hr or' pow power ob hp hf pf hv ov div pe qv
      (cd_add w am am mm) fv ta ii with low|⟨fe,av⟩
  · exact op_six_compare w two three four hr or' pow power hp hf pf hv fv ta ii low lp
  have bp := am_congr w pf (am_one_right w (cd_axis w hp.1)) am_refl fe
  have uv := (am_cancel w hp.2.1 (am_move w bu bp am_refl am_refl) pv).mpr am_refl
  have rd : ¬ CountDvd Q e o r d := fun hit =>
    read_no_back w ⟨e,count_one w,am_one_live w,three⟩
      (within_trans w (op_odd_prime_gap w two three five hr or').1 (divisor_within w hr.1 pd.2.1 hit))
  have low := (op_mixed_multiple w two three five ha ov av fa).resolve_right
    (op_mixed_close w two three hr rd pow power hp bp second uv pe hy dy hv yv ax odd free)
  rcases hs_row_cases w a' v with same|diff
  · have rt' := (op_five_exception w two three four five hr or' pow second uv ov odd ax yv
      hy free (am_move w fa am_refl am_refl same)).2
    exact op_five_large w two three four five hr pow power hp bp hv
      ((op_odd_prime_gap w two three five hr or').2.resolve_left rt') fa low lp
  have cut := op_six_next w two three five (count_add w (rc_succ hd three) hd five)
    ha av fa ta ii low diff
  exact op_six_compare w two three four hr or' pow power hp (count_one w)
    (am_move w (am_one_right w (cd_axis w hp.1)) am_refl am_refl (am_rev bp))
    hv am_one_left ta ii cut lp

#print axioms op_six_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
