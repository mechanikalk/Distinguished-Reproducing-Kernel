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

/-- The two complementary inputs x+y=p give the same return test.
    The products px and py account for the two different squares. -/
theorem op_mirror (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (xy : IntrinsicSum Q x y p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (pb : CountDvd Q e o p b) : CountDvd Q e o p s := by
  obtain ⟨t,_,xt⟩ := cd_mul w hx hy
  obtain ⟨r,_,pr⟩ := cd_mul w hp hx
  obtain ⟨u,_,pu⟩ := cd_mul w hp hy
  have at' := ad_right w (an_group w) xy xx (aq_comm w xt (cd_axis w hy)) pr
  have tc := ad_right w (an_group w) xy xt yy pu
  obtain ⟨v,bu⟩ := (an_group w).reversible.toProbeSum.total b u
  have rs := raq_medial w ae tc at' (an_swap w ce) bu
  exact cd_diff w hp (rc_succ (count_mul w hy hy yy) ce) ⟨x,hx,pr⟩
    (cd_add w pb ⟨y,hy,pu⟩ bu) rs

/-- Reduce the input along its return gaps. A zero remainder would
    make the same divisor divide the unit. -/
theorem op_reduce_root (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (root : TurnRoot Q e o p) :
    ∃ y c s, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Smaller Q e o y p ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s := by
  obtain ⟨x,a,b,hx,xx,ae,pb⟩ := root
  obtain ⟨k,y,hk,hy,yp,l,pk,ly⟩ := residue_exists w hx hp np
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have yx := residue_add_multiple w hy hp np hk pk (an_swap w ly)
  have ca := residue_mul w hp np yx yx yy xx
  have sb := residue_add_right w hp np ca (count_one w) ce ae
  have ps := residue_dvd_transport w hp (residue_symm sb) pb
  refine ⟨y,c,s,hy,?_,yp,yy,ce,ps⟩
  intro yo
  have co := (am_zero w yy).mpr (.inl yo)
  have es := (rc_add_zero w co).mp (an_swap w ce)
  obtain ⟨v,hv,pv⟩ := cd_move w ps am_refl (am_rev es)
  exact ne (factor_one w hp hv pv).1

/-- The two complementary rows below an odd divisor cannot both be odd.
    Choose an even input without losing the specified divisor. -/
theorem op_even_divisor_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b := by
  obtain ⟨x,a,b,hx,nx,xp,xx,ae,pb⟩ := op_reduce_root w hp np ne root
  have hd := rc_succ (count_one w) two
  rcases cd_decide w hd hx with dx|ox
  · exact ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb⟩
  obtain ⟨y,hy,ny,xy⟩ := xp
  have dy : CountDvd Q e o d y := by
    apply (cd_decide w hd hy).resolve_right
    intro oy
    have pd := residue_add w hd (roc_live w (count_one w) two)
      (op_odd w two hx ox) (op_odd w two hy oy) xy two
    exact odd (residue_dvd_transport w hd (residue_symm pd) (cd_self w hd))
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  exact ⟨y,c,s,hy,ny,dy,⟨x,hx,nx,an_swap w xy⟩,yy,ce,op_mirror w hp hx hy xy xx ae yy ce pb⟩

theorem op_even_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b := by
  exact op_even_divisor_root w two hp.1 hp.2.1 hp.2.2.1 odd root

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If a prime factor is beyond the input, its complement lies within
    the input. The prime occurs only once and no other such prime occurs. -/
theorem op_large (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q b) :
    Within Q e o q x ∧ (¬ CountDvd Q e o p q) ∧
    (∀ r, CountPrime Q e o r → Smaller Q e o x r → CountDvd Q e o r b → SameRow Q r p) ∧
    (CountPrime Q e o b ↔ SameRow Q q e) := by
  have ha := count_mul w hx hx xx
  have nb := roc_live w ha ae
  have nq : ¬ SameRow Q q o := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  have qx := (op_small w hx nx xx ae hp.1 hq pq).resolve_left (read_no_back w xp)
  have miss : ∀ r, rc_count Q e o r → Smaller Q e o x r → ¬ CountDvd Q e o r q :=
    fun _ hr xr rq => read_no_back w xr (within_trans w (divisor_within w hr nq rq) qx)
  refine ⟨qx,miss p hp.1 xp,?_,?_,?_⟩
  · intro r hr xr rb
    obtain ⟨k,hk,rk⟩ := (count_euclid w hr hp.1 hq pq rb).resolve_right (miss r hr.1 xr)
    have ke := (hp.2.2.2 r k hr.1 hk rk).resolve_left hr.2.2.1
    exact am_rev (am_congr w rk (am_one_right w (cd_axis w hr.1)) am_refl ke)
  · intro prime
    exact (prime.2.2.2 p q hp.1 hq pq).resolve_left hp.2.2.1
  intro qe
  have bp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
  exact ⟨rc_succ ha ae,nb,fun be => hp.2.2.1 (am_trans (am_rev bp) be),
    fun r v hr hv rv => hp.2.2.2 r v hr hv (am_move w rv am_refl am_refl bp)⟩

/-- First choose a prime above the bound on all small input norms.
    Reduce its root and choose the even orientation. The chosen input
    must still exceed the original bound. -/
theorem op_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) :
    ∃ x a b p q, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      CountPrime Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q b ∧
      Within Q e o q x ∧ (¬ CountDvd Q e o p q) ∧
      (∀ r, CountPrime Q e o r → Smaller Q e o x r → CountDvd Q e o r b → SameRow Q r p) ∧
      (CountPrime Q e o b ↔ SameRow Q q e) := by
  obtain ⟨t,ht,mm⟩ := cd_mul w hm hm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,te⟩ := plus t e
  obtain ⟨l,je⟩ := plus j e
  have td := az_rotate w te two je
  obtain ⟨y,g,h,hy,_,yy,ge,⟨p,hp,ph⟩,avoid⟩ := op_avoid w (rc_succ (rc_succ ht te) je)
  have outside : ¬ Within Q e o p l := fun pl => avoid p hp pl ph
  have odd : ¬ CountDvd Q e o d p := by
    rintro ⟨v,hv,dv⟩
    have pd := count_prime_even w hp two hv (ad_right w (an_group w) two am_one_left am_one_left dv)
    exact outside ⟨t,ht,(ag_rows w (am_rev pd) am_refl am_refl).mp (an_swap w td)⟩
  obtain ⟨x,a,b,hx,nx,dx,xp,xx,ae,q,hq,pq⟩ := op_even_root w two hp odd ⟨y,g,h,hy,yy,ge,ph⟩
  have mx : Smaller Q e o m x := by
    apply (op_bound w hx hm).resolve_left
    intro xm
    obtain ⟨v,_,mv⟩ := cd_mul w hm hx
    have self : Within Q e o t t := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have at' := op_target_bound w hx xm xx mv
      (op_target_bound w hm xm (aq_comm w mv (cd_axis w hx)) mm self)
    have bj := (op_shift w (an_swap w ae) (an_swap w te)).mpr at'
    have pb := divisor_within w hp.1 (roc_live w (count_mul w hx hx xx) ae)
      (show CountDvd Q e o p b from ⟨q,hq,pq⟩)
    exact outside (within_trans w pb (within_trans w bj ⟨e,count_one w,je⟩))
  exact ⟨x,a,b,p,q,hx,mx,dx,xx,ae,hp,xp,hq,pq,op_large w hx nx xx ae hp xp hq pq⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Two even roots below the same odd prime agree. For an ordered pair,
    the prime must divide the difference or the sum. The difference is
    too small and the even sum cannot reach twice the prime. -/
theorem op_ordered_roots (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (ps : CountDvd Q e o p s)
    (hk : rc_count Q e o k) (xk : IntrinsicSum Q x k y) : SameRow Q x y := by
  rcases hs_row_cases w k o with ko|nk
  · exact (rc_add_zero w ko).mp xk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,xy⟩ := plus x y
  have ht := count_add w hx hy xy
  obtain ⟨u,_,xu⟩ := cd_mul w hx hy
  obtain ⟨v,_,xv⟩ := cd_mul w hx hk
  obtain ⟨j,_,yj⟩ := cd_mul w hy hk
  obtain ⟨l,hl,tl⟩ := cd_mul w ht hk
  have av := ag_distrib w xk xx xv xu
  have uj := ag_distrib w xk (aq_comm w xu (cd_axis w hy)) yj yy
  have vj := ad_right w (an_group w) xy xv yj tl
  have al := az_rotate w av vj uj
  have bl := bezout_translate w al (an_swap w ae) (an_swap w ce)
  have pl := cd_diff w hp.1 hl pb ps bl
  have ky : Within Q e o k y := ⟨x,hx,an_swap w xk⟩
  have ny : ¬ SameRow Q y o := fun yo => nk (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl yo).mp xk)).2
  have nt : ¬ SameRow Q t o := fun to' => ny (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hy) ((ag_rows w am_refl am_refl to').mp xy)).2
  have pt := (count_euclid w hp ht hk tl pl).resolve_right
    (fun pk => read_no_back w yp (within_trans w (divisor_within w hp.1 nk pk) ky))
  have tp : ¬ SameRow Q t p := fun eq => odd (cd_move w (cd_add w dx dy xy) am_refl eq)
  obtain ⟨g,pp⟩ := plus p p
  have gt := op_twice w hp.1 nt pt tp pp
  obtain ⟨r,xr⟩ := plus x p
  obtain ⟨h,hh,_,yh⟩ := id yp
  have tr := (op_shift w xy xr).mpr ⟨h,hh,yh⟩
  exact (read_no_back w xp ((op_shift w pp (an_swap w xr)).mp (within_trans w gt tr))).elim

/-- The even representative below an odd prime with a root exists and
    is forced independently of the initial root or the chosen quotient. -/
theorem op_single_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b ∧
      ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Smaller Q e o y p →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountDvd Q e o p s → SameRow Q y x := by
  obtain ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb⟩ := op_even_root w two hp odd root
  refine ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb,?_⟩
  intro y c s hy dy yp yy ce ps
  rcases rc_distance w hy hx with ⟨k,hk,yk|xk⟩
  · exact op_ordered_roots w hp odd hy dy yp yy ce ps hx dx xp xx ae pb hk yk
  exact am_rev (op_ordered_roots w hp odd hx dx xp xx ae pb hy dy yp yy ce ps hk xk)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- On the even inputs a prime of the current norm has appeared
    earlier exactly when the input has reached that prime. -/
theorem op_earlier (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) :
    Within Q e o p x ↔
      ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s := by
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dp pb) ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  obtain ⟨r,u,v,hr,_,dr,rp,rr,ue,pv,only⟩ := op_single_root w two hp odd ⟨x,a,b,hx,xx,ae,pb⟩
  constructor
  · intro px
    have rx := (op_bound w hx hr).resolve_left (fun xr => read_no_back w rp (within_trans w px xr))
    exact ⟨r,u,v,hr,dr,rx,rr,ue,pv⟩
  rintro ⟨y,c,s,hy,dy,yx,yy,ce,ps⟩
  apply (op_bound w hp.1 hx).resolve_right
  intro xp
  obtain ⟨k,hk,_,yk⟩ := id yx
  have yp := (op_bound w hp.1 hy).resolve_left
    (fun py => read_no_back w xp (within_trans w py ⟨k,hk,yk⟩))
  have eq := am_trans (only x a b hx dx xp xx ae pb) (am_rev (only y c s hy dy yp yy ce ps))
  exact read_no_back w yx ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The divisor sum at a prime power, multiplied by the predecessor
    of the prime, falls one step short of the next power. At each
    step the two products share a summand and differ by p versus m. -/
theorem op_geometric (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (pe : IntrinsicSum Q m e p) (pa : am_mul Q e o p a z) (mb : am_mul Q e o m b u) :
    IntrinsicSum Q u e z := by
  have unit := (divisor_read_unit w)
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  have rp := cd_axis w hp.1
  have rm := ad_axis w mb
  obtain ⟨g,pm,_⟩ := am_total w rp m
  refine rpow_induct pow (fun _ x => ∀ c s t v, DivisorRead Q e o x c s →
    am_mul Q e o p x t → am_mul Q e o m s v → IntrinsicSum Q v e t)
    ?_ ?_ h b z u power pa mb
  · intro _ _ _ xe _ _ _ _ first px ms
    have se := (divisor_read_unique w first unit xe).2
    have vm := am_congr w ms (am_one_right w rm) am_refl se
    have tp := am_congr w px (am_one_right w rp) am_refl xe
    exact (ag_rows w vm am_refl tp).mpr pe
  intro i j x y px ih ij py _ s t v last pt ms
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp px p).1 am_refl)
  obtain ⟨c,f',prev,_,_,_⟩ := divisor_read_exists w hx nx
  have ye := am_one_right w (cd_axis w (count_read_counts w last.2).1)
  obtain ⟨r,pf,re⟩ := op_recurrence w hp (rpow_succ px ij py) free ye py unit prev last
  obtain ⟨l,mf,_⟩ := am_total w rm f'
  obtain ⟨d,pl,_⟩ := am_total w rp l
  have mr := az_exchange w pm (aq_comm w pm rm) mf pf pl
  have dm := ag_distrib w re mr (am_one_right w rm) ms
  have dp := ag_distrib w (ih c f' y l prev py mf) pl (am_one_right w rp) pt
  exact bezout_translate w pe dm dp

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If p divides b and the cofactor in r is coprime to b, removing p
    from the greatest common divisor leaves just the unit. -/
theorem op_cofactor_gcd (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pb : CountDvd Q e o p b) (hq : rc_count Q e o q) (pq : am_mul Q e o p q r)
    (cop : CountCoprime Q e o b q) : CountGCD Q e o b r p := by
  have pr : CountDvd Q e o p r := ⟨q,hq,pq⟩
  obtain ⟨g,gcd⟩ := count_gcd w hb (count_mul w hp hq pq)
  obtain ⟨k,hk,pk⟩ := count_greatest w gcd hp pb pr
  have kg : CountDvd Q e o k g := ⟨p,hp,aq_comm w pk (cd_axis w hk)⟩
  have ke := cop k hk (cd_trans w kg gcd.2.1) (op_unscale w np hk pk pq gcd.2.2.1)
  have gp := am_congr w pk (am_one_right w (cd_axis w hp)) am_refl ke
  refine ⟨hp,pb,pr,?_⟩
  intro c l x y z hc hl lb lr lp cx cy
  exact gcd.2.2.2 c l x y z hc hl lb lr (am_move w lp am_refl (am_rev gp) am_refl) cx cy

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Retain a step precisely when its greatest common divisor with r is
    the unit. Every skipped prime already divides r. -/
theorem op_filtered (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hm : rc_count Q e o m) :
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ CountCoprime Q e o v r ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → (¬ CountDvd Q e o p r) →
        CountDvd Q e o p v := by
  refine rc_induct hm (fun a => ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
    CountCoprime Q e o v r ∧ ∀ p, CountPrime Q e o p → Within Q e o p a →
      (¬ CountDvd Q e o p r) → CountDvd Q e o p v) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,am_one_live w,?_,?_⟩
    · rintro c hc ⟨k,hk,ck⟩ _
      exact (factor_one w hc hk ck).1
    rintro p hp ⟨d,hd,pd⟩ _
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp pd)).1).elim
  rintro a b ha ⟨v,hv,nv,cop,prev⟩ ab
  have hb := rc_succ ha ab
  obtain ⟨g,gcd⟩ := count_gcd w hb hr
  rcases hs_row_cases w g e with ge|ng
  · obtain ⟨z,hz,bv⟩ := cd_mul w hb hv
    refine ⟨z,hz,fun zo => ((am_zero w bv).mp zo).elim (roc_live w ha ab) nv,?_,?_⟩
    · intro c hc cz cr
      apply (hs_row_cases w c e).resolve_right
      intro ne
      have nc : ¬ SameRow Q c o := by
        obtain ⟨_,_,prod⟩ := cr
        exact fun co => nr ((am_zero w prod).mpr (.inl co))
      obtain ⟨q,hq,qc⟩ := count_prime_factor w hc nc ne
      have qr := cd_trans w qc cr
      rcases count_euclid w hq hb hv bv (cd_trans w qc cz) with qb|qv
      · obtain ⟨k,hk,qk⟩ := cd_move w (count_greatest w gcd hq.1 qb qr) am_refl ge
        exact hq.2.2.1 (factor_one w hq.1 hk qk).1
      exact hq.2.2.1 (cop q hq.1 qv qr)
    intro p hp pb miss
    rcases odd_upper w ab pb with pa|same
    · exact cd_trans w (prev p hp pa miss) ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩
    exact ⟨v,hv,am_move w bv (am_rev same) am_refl am_refl⟩
  refine ⟨v,hv,nv,cop,?_⟩
  intro p hp pb miss
  rcases odd_upper w ab pb with pa|same
  · exact prev p hp pa miss
  obtain ⟨k,hk,gk⟩ := cd_move w gcd.2.1 am_refl (am_rev same)
  have ke := (hp.2.2.2 g k gcd.1 hk gk).resolve_left ng
  have pg := am_congr w gk (am_one_right w (cd_axis w gcd.1)) am_refl ke
  exact (miss (cd_move w gcd.2.2.1 (am_rev pg) am_refl)).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Match the prescribed remainder modulo r while retaining every
    small prime outside r. Adding (m+1)vr preserves both readings
    and puts the resulting count strictly beyond m. -/
theorem op_match (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) :
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ Smaller Q e o m u ∧
      CongruentCount Q e o r u k ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → (¬ CountDvd Q e o p r) →
        CountDvd Q e o p u := by
  obtain ⟨v,hv,nv,cop,all⟩ := op_filtered w hr nr hm
  obtain ⟨x,hx,xk,vx⟩ := crt_term w hr hv nr cop hk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,mj⟩ := plus m e
  have hj := rc_succ hm mj
  obtain ⟨a,ha,vr⟩ := cd_mul w hv hr
  obtain ⟨b,hb,aj⟩ := cd_mul w ha hj
  have nb := aq_live w aj (aq_live w vr nv nr) (roc_live w hm mj)
  obtain ⟨u,xb⟩ := plus x b
  have nu : ¬ SameRow Q u o := fun uo => nb (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hb) ((ag_rows w am_refl am_refl uo).mp xb)).2
  have jb := divisor_within w hj nb ⟨a,ha,aq_comm w aj (cd_axis w hj)⟩
  obtain ⟨d,hd,jd⟩ := within_trans w jb ⟨x,hx,an_swap w xb⟩
  obtain ⟨t,dt⟩ := plus d e
  have ab : CountDvd Q e o a b := ⟨j,hj,aj⟩
  have rb : CountDvd Q e o r b := cd_trans w ⟨v,hv,aq_comm w vr (cd_axis w hr)⟩ ab
  have vu := cd_add w vx (cd_trans w ⟨r,hr,vr⟩ ab) xb
  obtain ⟨l,hl,rl⟩ := rb
  have xu := residue_add_multiple w hx hr nr hl rl xb
  exact ⟨u,count_add w hx hb xb,nu,⟨t,rc_succ hd dt,roc_live w hd dt,
    az_rotate w mj (an_swap w dt) jd⟩,residue_trans w hr (residue_symm xu) xk,
    fun p hp pm miss => cd_trans w (all p hp pm miss) vu⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Compare z + (x + 1) and 1 + x(y + 1). The common total differs
    from both z and the unit by a multiple of q. -/
theorem op_negate_mul (w : rw_marked Q e o f M D P) (hq : CountPrime Q e o q)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e a) (ye : IntrinsicSum Q y e b)
    (qa : CountDvd Q e o q a) (qb : CountDvd Q e o q b)
    (xy : am_mul Q e o x y z) : CongruentCount Q e o q z e := by
  have hb := rc_succ hy ye
  obtain ⟨t,_,xb⟩ := cd_mul w hx hb
  have zx := ag_distrib w ye xy (am_one_right w (cd_axis w hx)) xb
  obtain ⟨v,te⟩ := (an_group w).reversible.toProbeSum.total t e
  have za := az_rotate w zx xe te
  obtain ⟨i,hi,qi⟩ := qa
  obtain ⟨j,hj,qj⟩ := cd_trans w qb ⟨x,hx,aq_comm w xb (cd_axis w hb)⟩
  exact residue_trans w hq.1
    (residue_add_multiple w (count_mul w hx hy xy) hq.1 hq.2.1 hi qi za)
    (residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1 hj qj (an_swap w te)))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At distinct even inputs sharing an odd prime, either the sum or
    the positive gap is a multiple of that prime. Both are even, so
    the sum reaches at least twice the prime in either case. -/
theorem op_root_sum_bound (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (hz : rc_count Q e o z) (dz : CountDvd Q e o d z) (xz : Smaller Q e o x z)
    (zz : am_mul Q e o z z g) (ge : IntrinsicSum Q g e r) (pr : CountDvd Q e o p r)
    (pp : IntrinsicSum Q p p l) (xt : IntrinsicSum Q x z t) : Within Q e o l t := by
  obtain ⟨k,hk,nk,xk⟩ := xz
  have ht := count_add w hx hz xt
  obtain ⟨u,_,xu⟩ := cd_mul w hx hz
  obtain ⟨v,_,xv⟩ := cd_mul w hx hk
  obtain ⟨j,_,zj⟩ := cd_mul w hz hk
  obtain ⟨m,hm,tm⟩ := cd_mul w ht hk
  have av := ag_distrib w xk xx xv xu
  have uj := ag_distrib w xk (aq_comm w xu (cd_axis w hz)) zj zz
  have vj := ad_right w (an_group w) xt xv zj tm
  have bm := bezout_translate w (az_rotate w av vj uj) (an_swap w ae) (an_swap w ge)
  rcases count_euclid w hp ht hk tm (cd_diff w hp.1 hm pb pr bm) with pt|pk
  · have nz : ¬ SameRow Q z o := fun zo => nk (ro_proper w (roc_nonnegative w hx)
      (roc_nonnegative w hk) ((ag_rows w am_refl am_refl zo).mp xk)).2
    have nt : ¬ SameRow Q t o := fun to' => nz (ro_proper w (roc_nonnegative w hx)
      (roc_nonnegative w hz) ((ag_rows w am_refl am_refl to').mp xt)).2
    exact op_twice w hp.1 nt pt (fun tp => odd (cd_move w (cd_add w dx dz xt) am_refl tp)) pp
  have dk := cd_diff w (rc_succ (count_one w) two) hk dx dz xk
  have lk := op_twice w hp.1 nk pk (fun kp => odd (cd_move w dk am_refl kp)) pp
  have kz : Within Q e o k z := ⟨x,hx,an_swap w xk⟩
  exact within_trans w (within_trans w lk kz) ⟨x,hx,an_swap w xt⟩

/-- Reflect the first even input in the prime. The reflected point
    attains the lower bound on the sum and is the next even hit. -/
theorem op_next (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b) :
    ∃ y c s l, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ CountDvd Q e o d y ∧
      Smaller Q e o x y ∧ IntrinsicSum Q p p l ∧ IntrinsicSum Q y x l ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s ∧
      ∀ z g r, rc_count Q e o z → CountDvd Q e o d z → Smaller Q e o x z →
        am_mul Q e o z z g → IntrinsicSum Q g e r → CountDvd Q e o p r → Within Q e o y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,hk,nk,xk⟩ := xp
  obtain ⟨y,pk⟩ := plus p k
  have hy := count_add w hp.1 hk pk
  have ny : ¬ SameRow Q y o := fun yo => nk (ro_proper w (roc_nonnegative w hp.1)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl yo).mp pk)).2
  obtain ⟨j,hj,dk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have xj := az_rotate w xk (ad_right w (an_group w) two am_one_left am_one_left dk) pk
  have lt : Smaller Q e o x y :=
    ⟨j,hj,aq_live w dk (roc_live w (count_one w) two) nk,xj⟩
  obtain ⟨l,pp⟩ := plus p p
  have xy := az_rotate w xk (an_swap w pk) pp
  obtain ⟨u,_,kk⟩ := cd_mul w hk hk
  obtain ⟨v,ue⟩ := plus u e
  have pv := op_mirror w hp.1 hx hk xk xx ae kk ue pb
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  have ky := residue_add_multiple w hk hp.1 hp.2.1 (count_one w)
    (am_one_right w (cd_axis w hp.1)) (an_swap w pk)
  have vs := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 ky ky kk yy)
    (count_one w) ue ce
  refine ⟨y,c,s,l,hy,ny,cd_add w dx ⟨k,hk,dk⟩ xj,lt,pp,an_swap w xy,yy,ce,
    residue_dvd_transport w hp.1 vs pv,?_⟩
  intro z g r hz dz xz zz ge pr
  obtain ⟨t,xt⟩ := plus x z
  exact (op_shift w xy xt).mp
    (op_root_sum_bound w two hp odd hx dx xx ae pb hz dz xz zz ge pr pp xt)

end

#print axioms op_mirror
#print axioms op_reduce_root
#print axioms op_even_divisor_root
#print axioms op_even_root
#print axioms op_large
#print axioms op_far
#print axioms op_ordered_roots
#print axioms op_single_root
#print axioms op_earlier
#print axioms op_geometric
#print axioms op_cofactor_gcd
#print axioms op_filtered
#print axioms op_match
#print axioms op_negate_mul
#print axioms op_root_sum_bound
#print axioms op_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
