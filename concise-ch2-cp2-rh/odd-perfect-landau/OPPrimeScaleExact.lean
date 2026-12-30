import OPPrimeScaleShort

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

/-- The multiplier supplies one square, and its square reading
    is a nontrivial power of the original prime. -/
theorem op_prime_scale_exact {F S L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hS : CountPrime Q e o S) (sd : ¬ CountDvd Q e o S d) (ds : ¬ CountDvd Q e o d S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m j u)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u)
    (ke : IntrinsicSum Q k e L) (ss : am_mul Q e o S S r) :
    Smaller Q e o L r ∧ CongruentCount Q e o t p e ∧
    ∃ x i b h, rc_count Q e o x ∧ am_mul Q e o r x m ∧ (¬ CountDvd Q e o S x) ∧
      DivisorRead Q e o r i b ∧ CountDvd Q e o b a ∧ rpow_at Q e o p h b ∧ ¬ SameRow Q h o := by
  have hr := count_mul w hS.1 hS.1 ss
  have nr := aq_live w ss hS.2.1 hS.2.1
  have short := op_prime_scale_short w two three four five hS sd ds read odd perfect hp pow
    base am free sa ke ss
  obtain ⟨sm,_,_,om,ou,_⟩ := op_prime_multiplier w two hS sd ds read odd perfect hp pow base am free sa
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  obtain ⟨v,hv,sv⟩ := (count_euclid w hS hy hy yy sm).elim (fun h => h) (fun h => h)
  obtain ⟨x,hx,vv⟩ := cd_mul w hv hv
  have rx := aq_quad w sv sv ss vv yy
  have miss : ¬ CountDvd Q e o S x := by
    intro sx
    have hit := (count_euclid w hS hv hv vv sx).elim (fun h => h) (fun h => h)
    obtain ⟨z,_,rr⟩ := cd_mul w hr hr
    have ry : CountDvd Q e o r y := by
      obtain ⟨g,hg,sg⟩ := hit
      exact ⟨g,hg,am_compose w ss sg sv⟩
    have rl := op_prime_scale_order w two three four hS sd ds read odd perfect hp pow base am free sa
      ke ss rr (op_pair_dvd w hr hy ry ry rr yy)
    exact read_no_back w short (divisor_within w hr (roc_live w (rpow_count pow) ke) rl)
  have nx : ¬ SameRow Q x o := fun xo => base.1 ((am_zero w rx).mpr (.inr xo))
  obtain ⟨i,b,scan,_⟩ := divisor_read_exists w hr nr
  obtain ⟨j',V,rest,_⟩ := divisor_read_exists w hx nx
  have sq := rpow_succ (rpow_one w (cd_axis w hS.1)) two ss
  obtain ⟨sb,bv⟩ := op_chain_product w hS sq miss rx scan rest base
  have hb := (count_read_counts w scan.2).2.2
  have ba := op_peel w hS (op_period_power_count w hp.1 pow) sa hb sb
    ⟨V,(count_read_counts w rest.2).2.2,bv⟩
  obtain ⟨h,ph⟩ := op_local_factor w hp pow hb ba
  have nh : ¬ SameRow Q h o := by
    intro ho
    have be := rpow_congr w ph (rpow_zero (cd_axis w hp.1)) am_refl ho
    have rb := within_trans w (divisor_within w hS.1 nr ⟨S,hS.1,ss⟩) (op_sum_bound w scan)
    obtain ⟨g,hg,sg⟩ := rb
    have ds' := op_twice w (count_one w) hS.2.1 ⟨S,hS.1,am_one_left⟩ hS.2.2.1 two
    exact read_no_back w ⟨e,count_one w,am_one_live w,two⟩
      (within_trans w ds' ⟨g,hg,(ag_rows w am_refl am_refl be).mp sg⟩)
  obtain ⟨j',hj,je⟩ := (rc_cases (rpow_count ph)).resolve_left nh
  obtain ⟨q,_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj
  have pb : CountDvd Q e o p b := ⟨q,op_period_power_count w hp.1 pj,(rpow_step w pj je).mp ph⟩
  have fp := (op_prime_scale_floor w two three four five hS sd ds read odd perfect hp pow base am free sa).1
  have pt : ¬ SameRow Q p t := fun pt => read_no_back w ⟨d,rc_succ (count_one w) two,
    roc_live w (count_one w) two,az_rotate w four two five⟩
    (within_trans w fp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pt⟩)
  exact ⟨short,op_period_prime_class w (count_prime_three w two three) hp hS sq scan three pb pt,
    x,i,b,h,hx,rx,miss,scan,ba,ph,nh⟩

#print axioms op_prime_scale_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
