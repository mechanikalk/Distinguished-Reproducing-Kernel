import OPDecaBackBlock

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

/-- Every divisor of the remainder returns at odd length.
    At each step read the full prime power in the original
    remainder, then remove just one copy of that prime. -/
theorem op_deca_back_rest {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p F)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o F a n)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (x : X) (hx : rc_count Q e o x) (xr : CountDvd Q e o x r) : OPFreePeriod Q e o d p x := by
  refine row_count_descent w (fun x => CountDvd Q e o x r → OPFreePeriod Q e o d p x) ?_ hx xr
  intro x hx ih xr
  rcases hs_row_cases w x e with xe|ne
  · have de : ¬ CountDvd Q e o d e := by
      rintro ⟨u,hu,du⟩
      exact pd.2.2.1 (factor_one w pd.1 hu du).1
    exact ⟨e,x,de,rpow_one w (cd_axis w hx),residue_of_row w hp.1 hp.2.1 hx xe⟩
  have nx : ¬ SameRow Q x o := by
    obtain ⟨u,_,xu⟩ := xr
    exact fun xo => base.1 ((am_zero w xu).mpr (.inl xo))
  obtain ⟨q,hq,m,hm,qm⟩ := count_prime_factor w hx nx ne
  have qr := cd_trans w (show CountDvd Q e o q x from ⟨m,hm,qm⟩) xr
  obtain ⟨j,y,m',i,g,h,z,tj,full,_,_,power,rest,_,gz⟩ := op_split_read w hq base
  have gv : CountDvd Q e o g v := ⟨z,(count_read_counts w rest.2).2.2,gz⟩
  have back := op_deca_back_block w two three four five hp pt pow ta hq
    (fun dq => or' (cd_trans w dq qr)) full ((multiplicity_support w hq tj).mp qr)
    power (fun dg => ov (cd_trans w dg gv)) (cd_trans w gv vn)
  have mq := aq_comm w qm (cd_axis w hm)
  exact op_period_pair w pd hp.1 hp.2.1 qm back
    (ih m hm (cd_drop w hm hq.1 nx mq hq.2.2.1) (cd_trans w ⟨q,hq.1,mq⟩ xr))

/-- Five divides the remainder since the exceptional prime differs
    from five. Comparing m = 5B with m = yr transfers the odd return
    from five, B and r to the exceptional block y. -/
theorem op_deca_back {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p F)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ta : am_mul Q e o F a n) (tb : am_mul Q e o F b m)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (hs : CountPrime Q e o s) (st : ¬ SameRow Q s F)
    (full : rpow_at Q e o s j y) (yr : am_mul Q e o y r m) :
    OPFreePeriod Q e o d p y := by
  have hf := op_five_prime w two three four five
  have hb := (count_read_counts w first.2).2.2
  have hy := op_period_power_count w hs.1 full
  have hr := (count_read_counts w base.2).1
  have no := (multiplicity_power w hs full F).2 st
  have fr := (count_euclid w hf hy hr yr ⟨b,hb,tb⟩).resolve_left
    (fun hit => (multiplicity_support w hf no).mp hit am_refl)
  have rest := op_deca_back_rest w two three four five pd hp pt pow ta base or' ov vn
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨u,hu,du⟩
    exact pd.2.2.1 (factor_one w pd.1 hu du).1
  have whole := op_period_pair w pd hp.1 hp.2.1 tb (rest F hf.1 fr)
    ⟨e,b,de,rpow_one w (cd_axis w hb),op_hex_first w hp pow first⟩
  exact op_mixed_free_div w pd hp.1 hp.2.1 hy (aq_comm w yr (cd_axis w hr))
    (rest r hr (cd_self w hr)) whole

#print axioms op_deca_back_rest
#print axioms op_deca_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
