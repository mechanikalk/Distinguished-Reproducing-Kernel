import OPClassSevenLengthSingle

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

/-- Three divides the square root of m. If a further three
    remains after removing nine, the reading B contains nine.
    The return length then contains nine too. Otherwise the
    full block at three reads thirteen and seven divides p+1. -/
theorem op_class_seven_length {S I U V J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (ts : am_mul Q e o t S I) (iu : am_mul Q e o I U V)
    (hu : rc_count Q e o U) (tu : ¬ CountDvd Q e o t U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c v) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y m) (sa : am_mul Q e o V a v)
    (sb : am_mul Q e o V b z) (mm : IntrinsicSum Q m m z)
    (ke : IntrinsicSum Q k e L) (hJ : rc_count Q e o J)
    (jj : IntrinsicSum Q J J L) (th : am_mul Q e o t g J)
    (pe' : IntrinsicSum Q p e x) : CountDvd Q e o t g ∨ CountDvd Q e o S x := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have hl := rc_succ ht.1 four
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w one two)
    ⟨e,one,am_one_live w,three⟩
  have ot := op_oct_successor w two (cd_self w hd) three
  have nt := op_distinct_free w hs ht (fun st =>
    read_no_back w ⟨l,hl,roc_live w ht.1 four,seven⟩
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr st⟩)
  obtain ⟨F,hf,su⟩ := cd_mul w hs.1 hu
  have tf := op_reassociate w ts su iu
  have free : ¬ CountDvd Q e o t F := fun tF => (count_euclid w ht hs.1 hu su tF).elim nt tu
  have hb := (count_read_counts w first.2).2.2
  obtain ⟨i,hi,fb⟩ := cd_mul w hf hb
  have ti := op_reassociate w tf fb sb
  have tm := (count_euclid w ht hd (count_mul w hy hy yy) ((ri_double w two).mpr mm)
    ⟨i,hi,ti⟩).resolve_left td
  have ty : CountDvd Q e o t y := (count_euclid w ht hy hy yy tm).elim (fun a => a) (fun a => a)
  obtain ⟨r,hr,tr⟩ := ty
  obtain ⟨N,hN,tt⟩ := cd_mul w ht.1 ht.1
  obtain ⟨R,hR,rr⟩ := cd_mul w hr hr
  have nr := aq_quad w tr tr tt rr yy
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  rcases cd_decide w ht.1 hR with hit|miss
  · left
    obtain ⟨u,_,tn⟩ := cd_mul w ht.1 hN
    have um := op_pair_dvd w hN hN hit (cd_self w hN) tn (aq_comm w nr (cd_axis w hR))
    have ni := op_unscale w ht.2.1 hN tn ti (cd_add w um um mm)
    have nb := op_power_cancel w ht sq hf hb free fb ni
    have nl := op_power_length_order w two hp ht ot pe pow first ke sq nb
    exact op_unscale w ht.2.1 ht.1 tt th
      (op_power_cancel w ht sq hd hJ td ((ri_double w two).mpr jj) nl)
  right
  have live : ¬ SameRow Q R o := fun ro => base.1 ((am_zero w nr).mpr (.inr ro))
  obtain ⟨j,q,scan,_⟩ := divisor_read_exists w hN (aq_live w tt ht.2.1 ht.2.1)
  obtain ⟨j',q',rest,_,hq',_⟩ := divisor_read_exists w hR live
  have qq := (op_chain_product w ht sq miss nr scan rest base).2
  exact op_class_seven_single w two three four seven ts iu hu avoid hp pow sa tt scan ⟨q',hq',qq⟩ pe'

#print axioms op_class_seven_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
