import OPNineMore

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

variable {f' : X}

/-- Apply the second reading to the very same power that
    contributed p. The exceptional base three needs two more
    copies of the full power than the other bases do. -/
theorem op_nine_strict (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d f')
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q)
    (hy : rc_count Q e o y) (dy : am_mul Q e o d y q) (yv : am_mul Q e o y v m)
    (pm : am_mul Q e o p m g) (og : ¬ CountDvd Q e o d g)
    (seven : IntrinsicSum Q t l i) (ip : am_mul Q e o i p z) : Smaller Q e o z v := by
  have law := an_group w
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv
    ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  obtain ⟨r,t',l'',i',g',hr,rm,_,rt,rl,read,pg⟩ := op_donor w base hp ⟨v,hv,pv⟩
  obtain ⟨k,a,x',h,b,j,u,rk,pow,ax,free,power,second,_,bu⟩ := op_split_read w hr base
  have la := rpow_congr w rl pow am_refl (tally_unique w (hit_weight w r) rt rk)
  have gb := (divisor_read_unique w read power la).2
  obtain ⟨f'',hf,pf⟩ := cd_move w pg am_refl gb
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
  have am : CountDvd Q e o a m := ⟨x',hx,ax⟩
  have ht := rc_succ hd three
  obtain ⟨N,hN,tt⟩ := cd_mul w ht ht
  obtain ⟨b',_,na⟩ := cd_mul w hN ha
  have plus := law.reversible.toProbeSum.total
  have hl := rc_succ ht four
  have hi := count_add w ht hl seven
  obtain ⟨S,six⟩ := plus t t
  obtain ⟨U,eleven⟩ := plus N d
  obtain ⟨E,T,B,se,de,ne,df,ue,lt⟩ := op_nine_scale w two three four five six seven tt eleven
  have az := cd_add w am am mm
  obtain ⟨tr,alts⟩ := op_odd_prime_gap w two three five hr or'
  have rd : ¬ CountDvd Q e o r d := fun hit =>
    read_no_back w ⟨e,count_one w,am_one_live w,three⟩
      (within_trans w tr (divisor_within w hr.1 pd.2.1 hit))
  have unit : SameRow Q f'' e → CountDvd Q e o a v ∧ Within Q e o b' v := by
    intro fe
    have bp := am_congr w pf (am_one_right w (cd_axis w hp.1)) am_refl fe
    have uv := (am_cancel w hp.2.1 (am_move w bu bp am_refl am_refl) pv).mpr am_refl
    have av := op_nine_unit w two hr or' pow power hp bp pe hv qv az
    exact ⟨av,op_hept_min w two three four five six seven hr rd pow power hp bp second uv
      pe hy dy hv yv ax odd free av tt na⟩
  rcases alts with rt|fr
  · obtain ⟨c',_,ua⟩ := cd_mul w (count_add w hN hd eleven) ha
    have low : Within Q e o c' n := by
      rcases hs_row_cases w f'' e with fe|nj
      · obtain ⟨av,low⟩ := unit fe
        have big := op_nine_more w two ht (count_add w ht hd five) ha power.1 hy hv yv ax
          (fun tx => free (cd_move w tx (am_rev rt) am_refl)) ov av tt ne df eleven na ua low
        have nv := am_congr w fv am_one_left fe am_refl
        exact within_trans w big ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev nv)⟩
      exact op_nine_gap w two three four five hr or' pow power ob hp hf pf hv ov div pe qv az
        fv rt nj tt eleven ua
    exact op_nine_compare w hi se ue hr pow power hp hf pf hv fv ua low hl (roc_live w ht four)
      hd three tr (aq_comm w de (cd_axis w hl)) lt ip
  have low : Within Q e o b' n := by
    rcases op_seven_split w two three four five hr or' pow power ob hp hf pf hv ov div pe qv
        az fv tt na with low|⟨fe,_⟩
    · exact low
    have nv := am_congr w fv am_one_left fe am_refl
    exact within_trans w (unit fe).2 ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev nv)⟩
  exact op_nine_compare w hi se ne hr pow power hp hf pf hv fv na low hd (roc_live w (count_one w) two)
    hl (bezout_translate w two four five) fr de df ip

#print axioms op_nine_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
