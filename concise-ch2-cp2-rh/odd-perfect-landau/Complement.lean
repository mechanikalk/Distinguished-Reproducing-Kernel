import FactorScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- When the prime and the unit have the same remainder, the measured
    divisor sum advances by one class at every step of the power. -/
theorem op_power_residue (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pe : CongruentCount Q e o d p e) (ke : IntrinsicSum Q k e j) :
    CongruentCount Q e o d s j := by
  have unit := (divisor_read_unit w)
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  refine rpow_induct pow (fun k a => ∀ c s j, DivisorRead Q e o a c s →
    IntrinsicSum Q k e j → CongruentCount Q e o d s j) ?_ ?_ c s j read ke
  · intro _ _ ko ae _ _ _ first kj
    have se := (divisor_read_unique w first unit ae).2
    have ej := (rc_add_zero w ko).mp (an_swap w kj)
    exact residue_of_row w hd nd (count_read_counts w first.2).2.2 (am_trans se ej)
  intro k l x y px ih kl py _ _ j last lj
  have hx := (tally_input w ((multiplicity_power w hp px p).1 am_refl)).1
  have nx : ¬ SameRow Q x o := fun xo => last.1 ((am_zero w py).mpr (.inr xo))
  obtain ⟨b,u,prev,_,_,_⟩ := divisor_read_exists w hx nx
  have ye := am_one_right w (cd_axis w (count_read_counts w last.2).1)
  obtain ⟨r,pu,re⟩ := op_recurrence w hp (rpow_succ px kl py) free ye py unit prev last
  have rl := residue_mul w hd nd pe (ih b u l prev kl) pu am_one_left
  exact residue_add_right w hd nd rl (count_one w) re lj

/-- At an odd prime the sum of divisors is even exactly when the
    exponent is odd, including the unit power at exponent zero. -/
theorem op_power_parity (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s) :
    CountDvd Q e o d s ↔ ¬ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have sj := op_power_residue w hp pow read hd nd (op_odd w two hp.1 odd) ke
  constructor
  · intro ds dk
    obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) dk (residue_dvd_transport w hd sj ds) ke
    have de := (factor_one w hd hv dv).1
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)
  intro ok
  have jd := residue_add_right w hd nd (op_odd w two (rpow_count pow) ok) (count_one w) ke two
  exact residue_dvd_transport w hd (residue_symm (residue_trans w hd sj jd)) (cd_self w hd)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For a prime congruent to three modulo four, each power step exchanges
    the zero and unit remainders of the divisor sum. Evenness rules out one. -/
theorem op_minus_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (pm : CongruentCount Q e o l p t)
    (pow : rpow_at Q e o p k a) (read : DivisorRead Q e o a c s)
    (even : CountDvd Q e o d s) : CountDvd Q e o l s := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have unit := (divisor_read_unit w)
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  have test : CountDvd Q e o l s ∨ CongruentCount Q e o l s e := by
    refine rpow_induct pow (fun _ x => ∀ j u, DivisorRead Q e o x j u →
      CountDvd Q e o l u ∨ CongruentCount Q e o l u e) ?_ ?_ c s read
    · intro _ _ _ xe _ _ base
      have ue := (divisor_read_unique w base unit xe).2
      exact .inr (residue_of_row w hl nl (count_read_counts w base.2).2.2 ue)
    intro i j x y px ih ij py _ v curr
    obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp px p).1 am_refl)
    obtain ⟨h,u,prev,_,hu,_⟩ := divisor_read_exists w hx nx
    have ye := am_one_right w (cd_axis w (count_read_counts w curr.2).1)
    obtain ⟨r,pu,re⟩ := op_recurrence w hp (rpow_succ px ij py) pe ye py unit prev curr
    rcases ih h u prev with lu|ue
    · have lr : CountDvd Q e o l r := cd_trans w lu ⟨p,hp.1,aq_comm w pu (cd_axis w hu)⟩
      obtain ⟨m,hm,lm⟩ := lr
      exact .inr (residue_symm (residue_add_multiple w one hl nl hm lm (an_swap w re)))
    have rt := residue_mul w hl nl pm ue pu (am_one_right w (cd_axis w ht))
    have vl := residue_add_right w hl nl rt one re four
    exact .inl (residue_dvd_transport w hl (residue_symm vl) (cd_self w hl))
  rcases test with ls|se
  · exact ls
  have dl := cd_add w (cd_self w hd) (cd_self w hd) (az_rotate w three two four)
  have same := crt_restrict w hd (roc_live w one two) dl se
  obtain ⟨m,hm,dm⟩ := residue_dvd_transport w hd same even
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact (am_one_live w (rc_injective w two zero (factor_one w hd hm dm).1)).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every prime has remainder zero modulo the unit. With this choice
    the earlier pair removal tests every prime. Each removed pair
    contributes one factor to the root on the return from descent. -/
theorem op_all_pairs (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pairs : ∀ q j, CountPrime Q e o q → CountMultiplicity Q e o q n j → CountDvd Q e o d j) :
    ∃ y, rc_count Q e o y ∧ am_mul Q e o y y n := by
  have test : EvenMultiplicities Q e o o e n := by
    intro q j hq _ tj
    obtain ⟨k,hk,dk⟩ := pairs q j hq tj
    exact ⟨k,hk,ad_right w (an_group w) two am_one_left am_one_left dk⟩
  refine row_count_descent w (fun x => (¬ SameRow Q x o) →
    EvenMultiplicities Q e o o e x → ∃ y, rc_count Q e o y ∧ am_mul Q e o y y x) ?_ hn nn test
  intro x hx ih nx check
  rcases hs_row_cases w x e with xe|ne
  · exact ⟨e,count_one w,am_move w am_one_left am_refl am_refl (am_rev xe)⟩
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hx nx ne
  have na : ¬ SameRow Q a o := fun ao => nx ((am_zero w pa).mpr (.inr ao))
  have po : CongruentCount Q e o e p o := residue_symm
    (residue_add_multiple w (rc_null am_refl) (count_one w) (am_one_live w) hp.1
      am_one_left ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1)
  obtain ⟨b,hb,pb⟩ := even_multiplicities_repeat w hp po ha na pa check
  have nb : ¬ SameRow Q b o := fun bo => na ((am_zero w pb).mpr (.inr bo))
  obtain ⟨y,hy,yy⟩ := ih b hb (norm_pair_drop w hp hb nx pb pa) nb
    (even_multiplicities_pair w hp pb pa check)
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨z,hz,py⟩ := cd_mul w hp.1 hy
  exact ⟨z,hz,aq_quad w pp yy py py (am_compose w pp pb pa)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The full power and its complement inherit their actual scans from
    the given endpoint. Both quotient rows and both readings exist. -/
theorem op_split_read (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (read : DivisorRead Q e o n c s) :
    ∃ k a m h b j u, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
      am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧ DivisorRead Q e o a h b ∧
      DivisorRead Q e o m j u ∧ (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s := by
  obtain ⟨k,a,m,tk,pow,hm,nm,am,free⟩ := op_strip w hp (count_read_counts w read.2).1 read.1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,power,_⟩ := divisor_read_exists w ha na
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  exact ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,op_chain_product w hp pow free am power base read⟩

/-- At an odd endpoint an even reading comes from some prime with odd
    multiplicity. Search the smaller cofactor when the first chain misses. -/
theorem op_even_source (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (even : CountDvd Q e o d s) :
    ∃ p k, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧ ¬ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  refine row_count_descent w (fun x => ∀ i r, DivisorRead Q e o x i r →
    (¬ CountDvd Q e o d x) → CountDvd Q e o d r →
    ∃ p k, CountPrime Q e o p ∧ CountMultiplicity Q e o p x k ∧ ¬ CountDvd Q e o d k)
    ?_ (count_read_counts w read.2).1 c s read odd even
  intro x hx ih i r scan ox dr
  have ne : ¬ SameRow Q x e := by
    intro xe
    have re := (divisor_read_unique w scan (divisor_read_unit w) xe).2
    obtain ⟨u,hu,du⟩ := cd_move w dr am_refl re
    exact pd.2.2.1 (factor_one w hd hu du).1
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx scan.1 ne
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,_,bu⟩ := op_split_read w hp scan
  have hb := (count_read_counts w power.2).2.2
  have hu := (count_read_counts w base.2).2.2
  rcases count_euclid w pd hb hu bu dr with db|du
  · have op' : ¬ CountDvd Q e o d p := fun dp => ox (cd_trans w dp px)
    exact ⟨p,k,hp,tk,(op_power_parity w two hp op' pow power).mp db⟩
  have hm := (count_read_counts w base.2).1
  have ha := (count_read_counts w power.2).1
  have nae : ¬ SameRow Q a e := by
    intro ae
    have xm := am_congr w am am_one_left ae am_refl
    exact free (cd_move w px am_refl xm)
  have drop := cd_drop w hm ha scan.1 (aq_comm w am (cd_axis w hm)) nae
  have om : ¬ CountDvd Q e o d m := fun dm =>
    ox (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨q,l,hq,tl,ol⟩ := ih m hm drop j u base om du
  have qm := (multiplicity_support w hq tl).mpr (fun lo => ol (cd_zero w hd lo))
  have pq : ¬ SameRow Q p q := fun same => free (cd_move w qm (am_rev same) am_refl)
  have missing := (multiplicity_power w hp pow q).2 pq
  exact ⟨q,l,hq,tally_product w missing tl am (zero l).1,ol⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- An odd multiplicity forces an even power reading, hence an even
    total. The power used is the complete one in the original scan. -/
theorem op_supplies (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (tk : CountMultiplicity Q e o p n k)
    (ok : ¬ CountDvd Q e o d k) : CountDvd Q e o d s := by
  obtain ⟨l,a,m,h,b,j,u,tl,pow,_,_,power,base,_,bu⟩ := op_split_read w hp read
  have pn := (multiplicity_support w hp tk).mpr
    (fun ko => ok (cd_zero w (rc_succ (count_one w) two) ko))
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have lk := tally_unique w (hit_weight w p) tl tk
  have db := (op_power_parity w two hp op' pow power).mpr
    (fun dl => ok (cd_move w dl am_refl lk))
  exact cd_trans w db ⟨u,(count_read_counts w base.2).2.2,bu⟩

/-- An odd endpoint has odd divisor sum exactly when it is a square.
    In the forward direction the proof constructs the root. -/
theorem op_square_read (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n) :
    (¬ CountDvd Q e o d s) ↔ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y n := by
  have hd := rc_succ (count_one w) two
  constructor
  · intro no
    apply op_all_pairs w two (count_read_counts w read.2).1 read.1
    intro p k hp tk
    exact (cd_decide w hd (tally_output w (hit_weight w p) tk)).resolve_right
      (fun ok => no (op_supplies w two read odd hp tk ok))
  rintro ⟨y,hy,yy⟩ ds
  obtain ⟨p,k,_,tk,ok⟩ := op_even_source w two read odd ds
  have ny : ¬ SameRow Q y o := fun yo => read.1 ((am_zero w yy).mpr (.inl yo))
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hy ny
  have hj := tally_output w (hit_weight w p) tj
  obtain ⟨l,_,dj⟩ := cd_mul w hd hj
  have jj := ad_right w (an_group w) two am_one_left am_one_left dj
  have lk := tally_unique w (hit_weight w p) (tally_product w tj tj yy jj) tk
  exact ok ⟨j,hj,am_move w dj am_refl am_refl lk⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- In an odd perfect reading, halving the even chain halves the whole
    product. The half and the complementary sum must both be odd. -/
theorem op_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hu : rc_count Q e o u)
    (bu : am_mul Q e o b u s) (db : CountDvd Q e o d b) :
    (¬ CountDvd Q e o d u) ∧
      ∃ r, rc_count Q e o r ∧ am_mul Q e o d r b ∧ am_mul Q e o r u n ∧
        ¬ CountDvd Q e o d r := by
  obtain ⟨r,hr,dr⟩ := db
  obtain ⟨v,_,ru⟩ := cd_mul w hr hu
  have hd := rc_succ (count_one w) two
  obtain ⟨l,_,dn⟩ := cd_mul w hd hn
  have ls := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dn) perfect
  obtain ⟨t,dt,_⟩ := am_total w (cd_axis w hd) v
  have tl := am_trans (am_rev (am_assoc w dr ru bu dt)) (am_rev ls)
  have vn := (am_cancel w (roc_live w (count_one w) two) dt dn).mpr tl
  have rn := am_move w ru am_refl am_refl vn
  exact ⟨fun du => odd (cd_trans w du ⟨r,hr,aq_comm w rn (cd_axis w hu)⟩),
    r,hr,dr,rn,fun dv => odd (cd_trans w dv ⟨u,hu,rn⟩)⟩

/-- With a=p^k, b=2r and u=av, the equations bu=2n and n=am
    are equivalent to the single complementary equation m=rv. -/
theorem op_balance (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (na : ¬ SameRow Q a o) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (am : am_mul Q e o a m n) (dr : am_mul Q e o d r b) (av : am_mul Q e o a v u)
    (bu : am_mul Q e o b u s) :
    IntrinsicSum Q n n s ↔ am_mul Q e o r v m := by
  have hd := rc_succ (count_one w) two
  obtain ⟨l,_,dn⟩ := cd_mul w hd hn
  have nn := ad_right w (an_group w) two am_one_left am_one_left dn
  obtain ⟨t,_,rv⟩ := cd_mul w hr hv
  obtain ⟨j,da,_⟩ := am_total w (cd_axis w hd) a
  have jt := aq_quad w dr av da rv bu
  obtain ⟨g,at',_⟩ := am_total w (ad_axis w am) t
  obtain ⟨i,dg,_⟩ := am_total w (cd_axis w hd) g
  have si := am_assoc w da at' jt dg
  have cancel := am_cancel w (roc_live w (count_one w) two) dg dn
  constructor
  · intro perfect
    have il := am_trans (am_rev si) ((an_group w).single perfect nn)
    exact am_move w rv am_refl am_refl ((am_cancel w na at' am).mpr (cancel.mpr il))
  intro given
  have tm := am_congr w rv given am_refl am_refl
  have il := cancel.mp ((am_cancel w na at' am).mp tm)
  exact (ag_rows w am_refl am_refl (am_rev (am_trans si il))).mp nn

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two ways of building four agree on the same row. -/
theorem op_four (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) : am_mul Q e o d d l := by
  have hd := rc_succ (count_one w) two
  obtain ⟨a,_,dd⟩ := cd_mul w hd hd
  have al := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dd)
    (az_rotate w three two four)
  exact am_move w dd am_refl am_refl al

/-- An odd exponent whose successor has only one factor of two
    must have remainder one on division by four. -/
theorem op_successor_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) (ok : ¬ CountDvd Q e o d k)
    (ke : IntrinsicSum Q k e j) (miss : ¬ CountDvd Q e o l j) :
    CongruentCount Q e o l k e := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have jd := residue_add_right w hd nd (op_odd w two hk ok) (count_one w) ke two
  obtain ⟨u,hu,du⟩ := residue_dvd_transport w hd (residue_symm jd) (cd_self w hd)
  have dd := op_four w two three four
  have ou : ¬ CountDvd Q e o d u := by
    rintro ⟨v,hv,dv⟩
    exact miss ⟨v,hv,am_compose w dd dv du⟩
  have ed : Smaller Q e o e d := ⟨e,count_one w,am_one_live w,two⟩
  obtain ⟨v,a,hv,dv,ae⟩ := (count_class_quotient w hd nd (count_one w) ed).mp
    (op_odd w two hu ou)
  obtain ⟨r,da,_⟩ := am_total w (cd_axis w hd) a
  have lv := am_compose w dd dv da
  have rd := ag_distrib w ae da (am_one_right w (cd_axis w hd)) du
  obtain ⟨s,re⟩ := (an_group w).reversible.toProbeSum.total r e
  have sk := rc_injective w ((rc_add_step w two re).mp rd) ke am_refl
  exact residue_symm (residue_add_multiple w (count_one w) hl nl hv lv
    (an_swap w ((ag_rows w am_refl am_refl sk).mp re)))

/-- The prime and its exponent are separately forced to the unit class.
    The prime's class also gives a point of the unit column with this factor. -/
theorem op_both_classes (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (db : CountDvd Q e o d b) (miss : ¬ CountDvd Q e o l b) :
    CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧ TurnRoot Q e o p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have pe : CongruentCount Q e o l p e :=
    ((count_prime_classes w hp two three four).resolve_right
      (fun pt => miss (op_minus_power w two three four hp pt pow power db))).resolve_left
        (fun pd => op' (cd_move w (cd_self w hd) am_refl (am_rev pd)))
  have hk := tally_output w (hit_weight w p) ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have bj := op_power_residue w hp pow power hl (roc_live w ht four) pe ke
  have ok := (op_power_parity w two hp op' pow power).mp db
  have non : ¬ CountDvd Q e o l j := fun lj =>
    miss (residue_dvd_transport w hl (residue_symm bj) lj)
  exact ⟨pe,op_successor_class w two three four hk ok ke non,
    count_prime_root_classes w hp two three four (.inr pe)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Once the complementary reading is odd, every prime outside the
    selected row has even multiplicity at the original endpoint. -/
theorem op_only (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (am : am_mul Q e o a m n) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (hq : CountPrime Q e o q) (tl : CountMultiplicity Q e o q n l)
    (qp : ¬ SameRow Q q p) : CountDvd Q e o d l := by
  have hd := rc_succ (count_one w) two
  obtain ⟨r,tr⟩ := tally_exists w (hit_weight w q) (count_read_counts w base.2).1 base.1
  have ar := (multiplicity_power w hp pow q).2 (fun pq => qp (am_rev pq))
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1
  have rl := tally_unique w (hit_weight w q) (tally_product w ar tr am zero) tl
  have dr := (cd_decide w hd (tally_output w (hit_weight w q) tr)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tr miss))
  exact cd_move w dr am_refl rl

/-- Any odd endpoint whose sum has precisely one factor of two
    selects one prime with odd multiplicity. Its complement is a
    square, and both the prime and the exponent are one modulo four. -/
theorem op_shape (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (ds : CountDvd Q e o d s) (once : ¬ CountDvd Q e o l s) :
    ∃ p k a m y h b j u r, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
      (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
      TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
      DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
      rc_count Q e o r ∧ am_mul Q e o d r b ∧
      ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q q p) := by
  have hd := rc_succ (count_one w) two
  obtain ⟨z,hz,dz⟩ := id ds
  have oz : ¬ CountDvd Q e o d z := by
    rintro ⟨v,hv,dv⟩
    exact once ⟨v,hv,am_compose w (op_four w two three four) dv dz⟩
  have zz := ad_right w (an_group w) two am_one_left am_one_left dz
  obtain ⟨p,i,hp,ti,oi⟩ := op_even_source w two read odd ds
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  have ki := tally_unique w (hit_weight w p) tk ti
  have ok : ¬ CountDvd Q e o d k := fun dk => oi (cd_move w dk am_refl ki)
  have pn := (multiplicity_support w hp tk).mpr (fun ko => ok (cd_zero w hd ko))
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have db := (op_power_parity w two hp op' pow power).mpr ok
  have hu := (count_read_counts w base.2).2.2
  obtain ⟨ou,r,hr,dr,_,or'⟩ := op_half w two hz oz zz hu bu db
  have miss : ¬ CountDvd Q e o l b := fun lb => or'
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dr lb)
  obtain ⟨pe,ke,root⟩ := op_both_classes w two three four hp op' pow power db miss
  have hm := (count_read_counts w base.2).1
  have ha := (count_read_counts w power.2).1
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  refine ⟨p,k,a,m,y,h,b,j,u,r,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,
    hr,dr,?_⟩
  intro q l' hq tl
  constructor
  · intro ol
    exact (hs_row_cases w q p).resolve_right
      (fun qp => ol (op_only w two hp pow am base om ou hq tl qp))
  intro qp even
  have same := tally_unique w (hit_weight w p) (multiplicity_move w tl qp) tk
  exact ok (cd_move w even am_refl same)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For a complete chain with even reading 2r, a single v must
    solve both complementary equations. Conversely this witness at
    the two smaller scans forces perfection on the original endpoint. -/
theorem op_exchange (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (power : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (read : DivisorRead Q e o n c s) (hr : rc_count Q e o r) (dr : am_mul Q e o d r b) :
    IntrinsicSum Q n n s ↔
      ∃ v, rc_count Q e o v ∧ am_mul Q e o a v u ∧ am_mul Q e o r v m := by
  have hn := (count_read_counts w read.2).1
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have hb := (count_read_counts w power.2).2.2
  obtain ⟨nb,bu⟩ := op_chain_product w hp pow free am power base read
  constructor
  · intro perfect
    have an' : CountDvd Q e o a n := ⟨m,hm,am⟩
    obtain ⟨v,hv,av⟩ := op_power_cancel w hp pow hb hu nb bu (cd_add w an' an' perfect)
    exact ⟨v,hv,av,(op_balance w two power.1 hn hr hv am dr av bu).mp perfect⟩
  rintro ⟨v,hv,av,rv⟩
  exact (op_balance w two power.1 hn hr hv am dr av bu).mpr rv

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For an odd perfect number the total supplies the single factor
    of two. The full chain then satisfies the complementary equations. -/
theorem op_special (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ p k a m y h b j u r v, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
      (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
      TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
      DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
      rc_count Q e o r ∧ rc_count Q e o v ∧ am_mul Q e o d r b ∧
      am_mul Q e o a v u ∧ am_mul Q e o r v m ∧
      ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q q p) := by
  have hn := (count_read_counts w read.2).1
  have hd := rc_succ (count_one w) two
  obtain ⟨z,_,dz⟩ := cd_mul w hd hn
  have zs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dz) perfect
  have dn := am_move w dz am_refl am_refl zs
  have once : ¬ CountDvd Q e o l s := fun ls => odd
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dn ls)
  obtain ⟨p,k,a,m,y,h,b,j,u,r,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,hr,dr,unique⟩ :=
    op_shape w two three four read odd ⟨n,hn,dn⟩ once
  obtain ⟨v,hv,av,rv⟩ := (op_exchange w two hp pow am free power base read hr dr).mp perfect
  exact ⟨p,k,a,m,y,h,b,j,u,r,v,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,
    hr,hv,dr,av,rv,unique⟩

end

#print axioms op_power_residue
#print axioms op_power_parity
#print axioms op_minus_power
#print axioms op_all_pairs
#print axioms op_split_read
#print axioms op_even_source
#print axioms op_supplies
#print axioms op_square_read
#print axioms op_half
#print axioms op_balance
#print axioms op_four
#print axioms op_successor_class
#print axioms op_both_classes
#print axioms op_only
#print axioms op_shape
#print axioms op_exchange
#print axioms op_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
