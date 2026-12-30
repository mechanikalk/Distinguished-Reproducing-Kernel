import OPHeptLong

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A sevenfold cycle cannot close at a prime first reading.
    The block supplying seven has length three or seven.
    Both corrections use the same half of p+1. -/
theorem op_hept_cycle {F S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o T x m) (base : DivisorRead Q e o m j u)
    (ta : am_mul Q e o T a u) (odd : ¬ CountDvd Q e o d m) (rt : ¬ SameRow Q r T) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hf := op_seven_prime w two three four seven
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have dr := op_distinct_free w hr pd (fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq))
  have tm : CountDvd Q e o T m := ⟨x,hx,tx⟩
  have sr := op_seven_base w two three four five six seven hr dr pow base odd tm ta
  obtain ⟨q,y,v,i,z,H,B,N,c,s,J,hq,qf,jd,full,yv,scan,rh,fb,rz,hy',yy,read,sa⟩ :=
    op_hept_split w two three four five six seven hr rd rt pow ta base odd tm
  have hb := op_period_power_count w hr.1 rh
  rcases jd with jd|js
  · have sq := rpow_move w full am_refl jd am_refl
    have low := op_hept_square_lower w two hf hr sr rt hq sq scan hb fb rz
    have dd : Within Q e o d d := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have ot : ¬ CountDvd Q e o d t := by
      intro dt
      obtain ⟨r',hr',dr'⟩ := cd_diff w hd one (cd_self w hd) dt three
      exact pd.2.2.1 (factor_one w hd hr' dr').1
    have miss : ¬ SameRow Q r t := fun eq => read_no_back w
      ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,seven⟩
      (within_trans w sr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
    obtain ⟨fr,h',v',u',z',hh,he,vv,lu,uu,eq⟩ := op_hept_return w two three hf ht three dd ot
      miss hr rd pow first hp bp hx xx pe tx base.1 odd rt hq qf low sq yv scan rh fb rz hy' yy read sa
    have lv := am_compose w (op_four w two three four) lu ((ri_double w two).mpr uu)
    exact op_hept_short w two three four five six seven hr hq low hh he vv sq scan fr lv eq
  have long := rpow_move w full am_refl js am_refl
  have se := bezout_translate w four six seven
  have low := op_hept_power_lower w hf se hq qf long scan ⟨B,hb,fb⟩
  have ds : Within Q e o d S := within_trans w ⟨e,one,three⟩ ⟨t,ht.1,six⟩
  have os : ¬ CountDvd Q e o d T := fun dt => odd (cd_trans w dt tm)
  obtain ⟨fr,h',v',u',z',hh,he,vv,lu,uu,eq⟩ := op_hept_return w two three hf hf se ds os rt
    hr rd pow first hp bp hx xx pe tx base.1 odd rt hq qf low long yv scan rh fb rz hy' yy read sa
  exact op_hept_long w two three four six seven hr rt hq low hh he vv long scan fr lu uu eq

#print axioms op_hept_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
