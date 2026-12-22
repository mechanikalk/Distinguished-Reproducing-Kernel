import OPSpacingAfter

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

/-- The donor of three has a length-three reading above 21. Its
    common part with UA must contain a prime. That prime cannot
    come from U, so it is p and has unit class modulo three. -/
theorem op_class_seven_source {F S J U V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (ts : am_mul Q e o t S J)
    (ju : am_mul Q e o J U V) (hu : rc_count Q e o U) (tu : ¬ CountDvd Q e o t U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c v)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (sa : am_mul Q e o V a v) :
    CongruentCount Q e o t p e := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hS := op_seven_prime w two three four seven
  have hJ := count_mul w ht.1 hS.1 ts
  have ha := op_period_power_count w hp.1 pow
  obtain ⟨i,hi,ua⟩ := cd_mul w hu ha
  have ji := op_reassociate w ju ua sa
  have tv := cd_trans w (show CountDvd Q e o t J from ⟨S,hS.1,ts⟩) ⟨i,hi,ji⟩
  obtain ⟨q,j,r,h,b,hq,_,_,tj,full,read,tb⟩ := op_donor w base ht tv
  have ny : ¬ SameRow Q y o := fun yo => base.1 ((am_zero w yy).mpr (.inl yo))
  obtain ⟨n,tn⟩ := tally_exists w (hit_weight w q) hy ny
  have hn := tally_output w (hit_weight w q) tn
  obtain ⟨g,_,dn⟩ := cd_mul w hd hn
  have gj := tally_unique w (hit_weight w q) (tally_product w tn tn yy ((ri_double w two).mp dn)) tj
  have dj : CountDvd Q e o d j := ⟨n,hn,am_move w dn am_refl am_refl gj⟩
  obtain ⟨j',jj⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨unit,tj'⟩ := op_donor_three_class w two three hq full read dj jj tb
  obtain ⟨x,hx,qq⟩ := cd_mul w hq.1 hq.1
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨u,s,scan,_,hs,_⟩ := divisor_read_exists w hx (aq_live w qq hq.2.1 hq.2.1)
  obtain ⟨z,w',qz,qw,we⟩ := op_square_terms w two hq square scan am_refl
  have sv := op_donor_return w base hq tj full read (op_length_dvd w hq square scan full read three jj tj')
  obtain ⟨d',gd⟩ := count_gcd w hs hi
  have ne : ¬ SameRow Q d' e := by
    intro eq
    obtain ⟨a',_,js⟩ := cd_mul w hJ hs
    have je := am_move w (am_one_right w (cd_axis w hJ)) am_refl (am_rev eq) am_refl
    have sj := gd.2.2.2 s J a' v J hs hJ js ji je ⟨J,hJ,aq_comm w js (cd_axis w hs)⟩ sv
    have sq := op_at_least_seven w two three four seven hq unit
    have tf := az_rotate w four two five
    have fs := bezout_translate w ((ri_double w two).mp (op_four w two three four)) tf seven
    have tq := within_trans w ⟨d,hd,tf⟩ (within_trans w ⟨d,hd,fs⟩ sq)
    have jw := op_mul_limits w hq.1 hS.1 tq (within_trans w sq ⟨e,one,qz⟩) ts qw
    exact read_no_back w ⟨e,one,am_one_live w,we⟩
      (within_trans w (divisor_within w hs (aq_live w ts ht.2.1 hS.2.1) sj) jw)
  have nd : ¬ SameRow Q d' o := by
    obtain ⟨x',_,dx⟩ := gd.2.1
    exact fun eq => roc_live w (count_mul w hq.1 (rc_succ hq.1 qz) qw) we
      ((am_zero w dx).mpr (.inl eq))
  obtain ⟨r',hr,rd⟩ := count_prime_factor w gd.1 nd ne
  have rs := cd_trans w rd gd.2.1
  rcases count_euclid w hr hu ha ua (cd_trans w rd gd.2.2.1) with ru|ra
  · exact (avoid r' hr ru ((op_triple_class w two three hr hq.1 qz qw we rs).resolve_left
      (fun eq => tu (cd_move w ru eq am_refl)))).elim
  have pr := (hs_row_cases w p r').resolve_right fun miss =>
    (multiplicity_support w hr ((multiplicity_power w hp pow r').2 miss)).mp ra am_refl
  exact (op_triple_class w two three hp hq.1 qz qw we (cd_move w rs (am_rev pr) am_refl)).resolve_left pt

#print axioms op_class_seven_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
