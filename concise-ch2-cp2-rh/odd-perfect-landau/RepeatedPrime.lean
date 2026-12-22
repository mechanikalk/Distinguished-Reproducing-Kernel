import SplitWitness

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

/-- Each prime in an odd divisor of a square plus one is in the
    unit class modulo four. Multiplication preserves that class. -/
theorem op_odd_divisor_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (odd : ¬ CountDvd Q e o d b) (root : TurnRoot Q e o b) :
    CongruentCount Q e o l b e := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have nb : ¬ SameRow Q b o := fun bo => odd (cd_zero w hd bo)
  obtain ⟨x,a,s,hx,xx,ae,bs⟩ := root
  refine count_prime_induction w hb nb
    (fun q => CountDvd Q e o q b → CongruentCount Q e o l q e) ?_ ?_ (cd_self w hb)
  · intro q qe _
    exact residue_of_row w hl nl (count_move w (count_one w) (am_rev qe)) qe
  intro p q r hp hq _ ih pq rb
  have pb := cd_trans w (show CountDvd Q e o p r from ⟨q,hq,pq⟩) rb
  have qb := cd_trans w (show CountDvd Q e o q r from ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩) rb
  have pr : TurnRoot Q e o p := ⟨x,a,s,hx,xx,ae,cd_trans w pb bs⟩
  have pe := ((count_prime_root_iff w hp two three four).mp pr).resolve_left
    (fun pd => odd (cd_move w pb pd am_refl))
  exact residue_mul w hl nl pe (ih qb) pq am_one_left

/-- A count one step below a multiple of four is odd. A turn root
    would then make its successor congruent to two modulo four. -/
theorem op_no_turn (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (_hn : rc_count Q e o n)
    (bn : IntrinsicSum Q b e n) (ln : CountDvd Q e o l n) : ¬ TurnRoot Q e o b := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have dn := cd_trans w (show CountDvd Q e o d l from ⟨d,hd,op_four w two three four⟩) ln
  have odd : ¬ CountDvd Q e o d b := by
    intro db
    obtain ⟨j,hj,dj⟩ := cd_diff w hd one db dn bn
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  intro root
  have be := op_odd_divisor_class w two three four hb odd root
  have nd' := residue_add_right w hl nl be one bn two
  exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
    (residue_dvd_transport w hl nd' ln)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Expand a shift on the unit column before reducing by any divisor. -/
theorem op_lift_expand (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (pd : IntrinsicSum Q p d g)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    ∃ j v r m, am_mul Q e o p a j ∧ IntrinsicSum Q b j v ∧ am_mul Q e o p h r ∧
      am_mul Q e o r r m ∧ IntrinsicSum Q v m s := by
  have law := an_group w
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  obtain ⟨r,hr,ph⟩ := cd_mul w hp hh
  have xz := an_swap w (ad_right w law pd ph ((ri_double w two).mpr dbl) gh)
  have hz := count_add w hx hr xz
  obtain ⟨k,_,xr⟩ := cd_mul w hx hr
  obtain ⟨l,_,zx⟩ := cd_mul w hz hx
  obtain ⟨i,_,zr⟩ := cd_mul w hz hr
  obtain ⟨m,_,rr⟩ := cd_mul w hr hr
  obtain ⟨t,_,px⟩ := cd_mul w hp hx
  obtain ⟨j,_,pa⟩ := cd_mul w hp ha
  have ax := ad_right w law xz xx (aq_comm w xr (cd_axis w hr)) zx
  have km := ad_right w law xz xr rr zr
  have li := ag_distrib w xz zx zr zz
  have rt := ag_distrib w dbl ph ph px
  have kj := ad_right w law rt (aq_comm w xr (cd_axis w hr))
    (aq_comm w xr (cd_axis w hr)) (am_compose w px xx pa)
  obtain ⟨u,aj⟩ := law.reversible.toProbeSum.total a j
  have lk := bezout_translate w kj ax aj
  have um := bezout_translate w km lk li
  obtain ⟨v,bj⟩ := law.reversible.toProbeSum.total b j
  have ev := az_rotate w (an_swap w ae) aj bj
  have vm := bezout_translate w um ev (an_swap w ce)
  exact ⟨j,v,r,m,pa,bj,ph,rr,vm⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Multiplication by a positive count preserves a nonzero gap. -/
theorem op_growth_three_scale (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (xy : Smaller Q e o x y) (hx : am_mul Q e o h x a)
    (hy : am_mul Q e o h y b) : Smaller Q e o a b := by
  obtain ⟨g,hg,ng,xg⟩ := xy
  obtain ⟨i,hi,prod⟩ := cd_mul w hh hg
  exact ⟨i,hi,aq_live w prod nh ng,ag_distrib w xg hx prod hy⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two surviving terms of N(x + ph) are p² and (ph)².
    The first comes from p + p·x², since x² + 1 = p. -/
theorem op_lift_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c)
    (ce : IntrinsicSum Q c e s) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e b) : am_mul Q e o q b s := by
  have law := an_group w
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have hq := count_mul w hp hp pp
  have hi := count_mul w hh hh h2
  obtain ⟨j,u,r,m,pa,pj,ph,rr,um⟩ := op_lift_expand w two hp pd hh dbl gh xx ae zz ce
  obtain ⟨n,_,qn⟩ := cd_mul w hq hi
  have nm := am_congr w (aq_quad w pp h2 ph ph qn) rr am_refl am_refl
  have qi := am_move w qn am_refl am_refl nm
  have jp := ag_distrib w ae pa (am_one_right w (cd_axis w hp)) pp
  have qm := (ag_rows w (law.single pj (an_swap w jp)) am_refl am_refl).mp um
  obtain ⟨v,_,qb⟩ := cd_mul w hq (rc_succ hi ie)
  have mq := ag_distrib w ie qi (am_one_right w (cd_axis w hq)) qb
  exact am_move w qb am_refl am_refl (law.single mq (an_swap w qm))

/-- Four copies of N(h) equal p + 3. A common divisor must
    divide three, which cannot divide the turn reading p. -/
theorem op_lift_coprime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (h2 : am_mul Q e o h h i) (ie : IntrinsicSum Q i e b) :
    CountCoprime Q e o p b := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hi := count_mul w hh hh h2
  have hb := rc_succ hi ie
  have dh := (ri_double w two).mpr dbl
  obtain ⟨v,_,li⟩ := cd_mul w hl hi
  have xv := aq_quad w (op_four w two three four) h2 dh dh li
  have la := am_move w li am_refl am_refl (am_congr w xv xx am_refl am_refl)
  obtain ⟨u,_,lb⟩ := cd_mul w hl hb
  have al := ag_distrib w ie la (am_one_right w (cd_axis w hl)) lb
  have pt := bezout_translate w (an_swap w four) ae al
  intro r hr rp rb
  have ru := cd_trans w rb (show CountDvd Q e o b u from ⟨l,hl,aq_comm w lb (cd_axis w hb)⟩)
  obtain ⟨k,hk,rk⟩ := cd_diff w hr ht.1 rp ru pt
  rcases ht.2.2.2 r k hr hk rk with re|ke
  · exact re
  have tr := am_congr w rk (am_one_right w (cd_axis w hr)) am_refl ke
  have tp := cd_move w rp (am_rev tr) am_refl
  exact (op_no_turn w two three four ht.1 hl four (cd_self w hl)
    ⟨x,a,p,count_add w hh hh dbl,xx,ae,tp⟩).elim

/-- Every prime of p appears in the lift exactly twice as often as
    in p itself. This holds even when p has several prime factors. -/
theorem op_lift_tally (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o p b) (pp : am_mul Q e o p p q)
    (qb : am_mul Q e o q b s) (hr : CountPrime Q e o r) (rp : CountDvd Q e o r p) :
    (¬ CountDvd Q e o r b) ∧ ∀ k j, CountMultiplicity Q e o r p k →
      IntrinsicSum Q k k j → CountMultiplicity Q e o r s j := by
  have free : ¬ CountDvd Q e o r b := fun rb => hr.2.2.1 (cop r hr.1 rp rb)
  refine ⟨free,?_⟩
  intro k j tk kk
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w r) hb nb
  have lo := (hs_row_cases w l o).resolve_right
    (fun nl => free ((multiplicity_support w hr tl).mpr nl))
  exact tally_product w (tally_product w tk tk pp kk) tl qb ((rc_add_zero w lo).mpr am_refl)

/-- The lift splits into coprime factors p² and N(h). If p is
    prime, its multiplicity in N(z) is exactly two. -/
theorem op_lift_complete (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c)
    (ce : IntrinsicSum Q c e s) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e b) :
    am_mul Q e o q b s ∧ CountCoprime Q e o p b ∧ CountCoprime Q e o q b ∧
      (∀ r, CountPrime Q e o r → CountDvd Q e o r p →
        (¬ CountDvd Q e o r b) ∧ ∀ k j, CountMultiplicity Q e o r p k →
          IntrinsicSum Q k k j → CountMultiplicity Q e o r s j) ∧
      (CountPrime Q e o p → CountMultiplicity Q e o p s d) := by
  have qb := op_lift_factor w two hh dbl xx ae pd pp gh zz ce h2 ie
  have cop := op_lift_coprime w two hh dbl xx ae h2 ie
  have hx := count_add w hh hh dbl
  have hp := rc_succ (count_mul w hx hx xx) ae
  have hi := count_mul w hh hh h2
  have nb := roc_live w hi ie
  have exactHit := fun r (hr : CountPrime Q e o r) (rp : CountDvd Q e o r p) =>
    op_lift_tally w (rc_succ hi ie) nb cop pp qb hr rp
  refine ⟨qb,cop,?_,exactHit,?_⟩
  · intro u hu uq ub
    apply (hs_row_cases w u e).resolve_right
    intro ne
    have nu : ¬ SameRow Q u o := by
      intro uo
      obtain ⟨v,_,uv⟩ := ub
      exact nb ((am_zero w uv).mpr (.inl uo))
    obtain ⟨r,hr,ru⟩ := count_prime_factor w hu nu ne
    have rp := (count_euclid w hr hp hp pp (cd_trans w ru uq)).elim (fun h => h) (fun h => h)
    exact (exactHit r hr rp).1 (cd_trans w ru ub)
  intro prime
  have one := (multiplicity_power w prime (rpow_one w (cd_axis w hp)) p).1 am_refl
  exact (exactHit p prime (cd_self w hp)).2 e d one two

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Multiplication respects the two separate count comparisons. -/
theorem op_mul_limits (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hx : rc_count Q e o x)
    (ab : Within Q e o a b) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Within Q e o u v := by
  obtain ⟨c,_,bx⟩ := cd_mul w hb hx
  exact op_target_bound w hx ab ax bx (op_within_mul w hb xy bx by')

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Build a repeated prime and a different prime above a given bound.
    At h divisible by all the small counts, both N(2h) and N(h)
    avoid the small primes. The lift supplies the joint product hit. -/
theorem op_prime_cube_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ z c s p q r v, rc_count Q e o z ∧ Smaller Q e o m z ∧ CountDvd Q e o d z ∧
      am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      am_mul Q e o p p r ∧ am_mul Q e o r q v ∧ CountDvd Q e o v s ∧
      ∀ u, CountPrime Q e o u → CountDvd Q e o u s → Smaller Q e o m u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨j,me⟩ := plus m e
  have hj := rc_succ hm me
  obtain ⟨k,hk,nk,all⟩ := count_common_multiple w hj
  obtain ⟨h,hh,dk⟩ := cd_mul w hd hk
  have nh := aq_live w dk nd nk
  obtain ⟨x,dbl⟩ := plus h h
  have hx := count_add w hh hh dbl
  have nx := aq_live w ((ri_double w two).mpr dbl) nd nh
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  obtain ⟨i,hi,h2⟩ := cd_mul w hh hh
  obtain ⟨t,ie⟩ := plus i e
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨p,hp,pb⟩ := count_prime_factor w (rc_succ ha ae) (roc_live w ha ae)
    (fun be => aq_live w xx nx nx (rc_injective w ae zero be))
  obtain ⟨q,hq,qt⟩ := count_prime_factor w (rc_succ hi ie) (roc_live w hi ie)
    (fun te => aq_live w h2 nh nh (rc_injective w ie zero te))
  obtain ⟨g,bd⟩ := plus b d
  obtain ⟨z,hz,gh⟩ := cd_mul w (count_add w (rc_succ ha ae) hd bd) hh
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨l,_,bb⟩ := cd_mul w (rc_succ ha ae) (rc_succ ha ae)
  obtain ⟨lt,cop,_⟩ := op_lift_complete w two hh dbl xx ae bd bb gh zz ce h2 ie
  have ne : ¬ SameRow Q p q := fun pq => hq.2.2.1 (cop q hq.1 (cd_move w pb pq am_refl) qt)
  obtain ⟨r,hr,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨v,_,rq⟩ := cd_mul w hr hq.1
  have rl := op_pair_dvd w hp.1 (rc_succ ha ae) pb pb pp bb
  have vs := op_pair_dvd w hq.1 (rc_succ hi ie) rl qt rq lt
  have gg := count_add w (rc_succ ha ae) hd bd
  have hz' : CountDvd Q e o h z := ⟨g,gg,aq_comm w gh (cd_axis w hh)⟩
  have kz := cd_trans w (show CountDvd Q e o k h from ⟨d,hd,aq_comm w dk (cd_axis w hk)⟩) hz'
  have nz : ¬ SameRow Q z o := by
    intro zo
    have go' := ((am_zero w gh).mp zo).resolve_right nh
    exact nd (ro_proper w (roc_nonnegative w (rc_succ ha ae)) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl go').mp bd)).2
  have jz := divisor_within w hj nz (cd_trans w (all j hj (roc_live w hm me)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) kz)
  have mz := (op_bound w hz hm).resolve_left (fun zm =>
    read_no_back w ⟨e,count_one w,am_one_live w,me⟩ (within_trans w jz zm))
  have far : ∀ u, CountPrime Q e o u → CountDvd Q e o u s → Smaller Q e o m u := by
    intro u hu us
    refine (op_bound w hu.1 hm).resolve_left ?_
    intro um
    have uz := cd_trans w (all u hu.1 hu.2.1 (within_trans w um ⟨e,count_one w,me⟩)) kz
    obtain ⟨y,hy,uy⟩ := cd_diff w hu.1 (count_one w) (cd_trans w uz ⟨z,hz,zz⟩) us ce
    exact hu.2.2.1 (factor_one w hu.1 hy uy).1
  have ps := cd_trans w (show CountDvd Q e o p r from ⟨p,hp.1,pp⟩)
    (cd_trans w (show CountDvd Q e o r v from ⟨q,hq.1,rq⟩) vs)
  have qs := cd_trans w (show CountDvd Q e o q v from ⟨r,hr,aq_comm w rq (cd_axis w hq.1)⟩) vs
  exact ⟨z,c,s,p,q,r,v,hz,mz,cd_trans w ⟨k,hk,dk⟩ hz',zz,ce,hp,hq,ne,
    far p hp ps,far q hq qs,pp,rq,vs,far⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two orders in the diamond and the three distinct orders
    with a repeated step can use the very same factors. A joint
    product hit is both necessary and sufficient on the unit column. -/
theorem op_prime_cube_orders (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (xi : IntrinsicSum Q x i z) (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) :
    CountDvd Q e o v b ↔
      ∃ g h j k u, PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
        NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
        am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
        am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
        NormAt Q e o u v ∧ Divides Q e o i u z := by
  constructor
  · intro vb
    have hr := count_mul w hp.1 hp.1 pp
    have rb := cd_trans w (show CountDvd Q e o r v from ⟨q,hq.1,rq⟩) vb
    have qb := cd_trans w (show CountDvd Q e o q v from ⟨r,hr,aq_comm w rq (cd_axis w hq.1)⟩) vb
    obtain ⟨g,j,hg,gp,gg,jz⟩ := (op_repeated w hi hx xx ae xi hp.1 pp).mp rb
    obtain ⟨h,hh,hz,hq'⟩ := ((op_divisors w hi hx xx ae xi).1 q hq.1).2.2.mp qb
    have hj := gaussian_mul w hi hg hg gg
    obtain ⟨c,jc,_⟩ := gaussian_norm w hi hj
    have jr := row_norm_transport w jc (am_congr w (norm_mul w gp gp gg jc) pp am_refl am_refl)
    obtain ⟨u,jh,_⟩ := am_total w (gaussian_axis w hj) h
    have uz := (op_product w hi hx xx ae xi rq hj hh jz hz jr hq' jh).mp vb
    obtain ⟨s,us,_⟩ := gaussian_norm w hi (gaussian_mul w hi hj hh jh)
    have uv := row_norm_transport w us (am_congr w (norm_mul w jr hq' jh us) rq am_refl am_refl)
    obtain ⟨k,gh,_⟩ := am_total w (gaussian_axis w hg) h
    have hG := aq_comm w gh (gaussian_axis w hh)
    have kg := am_compose w gh hG (op_reassociate w gg gh jh)
    exact ⟨g,h,j,k,u,count_prime_norm w hi hp hg gp,count_prime_norm w hi hq hh hq',
      gp,hq',gg,gh,hG,jh,kg,uv,uz⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,uv,uz⟩
  exact op_norm_dvd w hi uz uv (op_line w hi hx xx ae xi).2.1

/-- Produce both prime steps above every bound in every turn.
    Every prime through the bound misses the whole endpoint norm. -/
theorem op_prime_cube_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ x a b z p q r v g h j k u, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      am_mul Q e o p p r ∧ am_mul Q e o r q v ∧ CountDvd Q e o v b ∧
      PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
      NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
      am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
      am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
      NormAt Q e o u v ∧ Divides Q e o i u z ∧
      ∀ y, CountPrime Q e o y → CountDvd Q e o y b → Smaller Q e o m y := by
  obtain ⟨x,a,b,p,q,r,v,hx,mx,dx,xx,ae,hp,hq,ne,mp,mq,pp,rq,vb,far⟩ :=
    op_prime_cube_hit w two hm
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  obtain ⟨g,h,j,k,u,hg,hh,gp,hq',gg,gh,hG,jh,kg,uv,uz⟩ :=
    (op_prime_cube_orders w hi hx xx ae xi hp hq pp rq).mp vb
  exact ⟨x,a,b,z,p,q,r,v,g,h,j,k,u,hx,mx,dx,xx,ae,xi,hp,hq,ne,mp,mq,pp,rq,vb,
    hg,hh,gp,hq',gg,gh,hG,jh,kg,uv,uz,far⟩

end

#print axioms op_odd_divisor_class
#print axioms op_no_turn
#print axioms op_lift_expand
#print axioms op_growth_three_scale
#print axioms op_lift_factor
#print axioms op_lift_coprime
#print axioms op_lift_tally
#print axioms op_lift_complete
#print axioms op_mul_limits
#print axioms op_prime_cube_hit
#print axioms op_prime_cube_orders
#print axioms op_prime_cube_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
