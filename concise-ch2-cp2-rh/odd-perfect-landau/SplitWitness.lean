import Complement
import FirstMarks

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

/-- The five obtained by taking four unit steps is the very same
    prime as the norm at two. -/
theorem op_five_prime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q) :
    CountPrime Q e o q := by
  obtain ⟨a,b,c,aa,ab,bc,_,prime,_⟩ := root_examples w
  have ad := (an_group w).single aa two
  have bl := am_congr w ab (op_four w two three four) ad ad
  have cq := (an_group w).single ((ag_rows w bl am_refl am_refl).mp bc) five
  exact ⟨rc_succ (rc_succ (rc_succ (rc_succ (count_one w) two) three) four) five,
    fun qo => prime.2.1 (am_trans cq qo),fun qe => prime.2.2.1 (am_trans cq qe),
    fun x y hx hy xy => prime.2.2.2 x y hx hy (am_move w xy am_refl am_refl (am_rev cq))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The scaled gap witnesses the comparison of the two products. -/
theorem op_within_mul (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (ab : Within Q e o a b) (ma : am_mul Q e o m a r) (mb : am_mul Q e o m b g) :
    Within Q e o r g := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,mx⟩ := cd_mul w hm hx
  exact ⟨y,hy,ag_distrib w ax ma mx mb⟩

theorem op_reassociate (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y a) (yz : am_mul Q e o y z b) (az : am_mul Q e o a z c) :
    am_mul Q e o x b c := by
  obtain ⟨v,xb,_⟩ := am_total w (ad_axis w xy) b
  exact am_move w xb am_refl am_refl (am_rev (am_assoc w xy yz az xb))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The reading at the square of a prime is the successor of the
    product of that prime and its successor. -/
theorem op_square_terms (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (kd : SameRow Q k d) :
    ∃ z u, IntrinsicSum Q p e z ∧ am_mul Q e o p z u ∧ IntrinsicSum Q u e b := by
  have ek := (ag_rows w am_refl am_refl (am_rev kd)).mp two
  have pp := (rpow_step w (rpow_one w (cd_axis w hp.1)) ek).mp pow
  obtain ⟨i,z,prev,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨j,hj,pj⟩
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  obtain ⟨u,pz,ue⟩ := op_recurrence w hp pow free
    (am_one_right w (cd_axis w (count_read_counts w power.2).1)) pp (divisor_read_unit w) prev power
  exact ⟨z,u,(divisor_prime w hp prev).2,pz,ue⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If q ≤ y < p and pq = y² + 1, the gaps h = y − q and r = p − y
    have a common quotient k = r − h in the two reflected products. -/
theorem op_mirror_pair (w : rw_marked Q e o f M D P) (hy : rc_count Q e o y)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (pq : am_mul Q e o p q s)
    (yp : Smaller Q e o y p) (qy : Within Q e o q y) :
    ∃ h r k a b u v, rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
      IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a e u ∧ am_mul Q e o q k u ∧
      am_mul Q e o r r b ∧ IntrinsicSum Q b e v ∧ am_mul Q e o p k v := by
  obtain ⟨h,hh,qh⟩ := qy
  obtain ⟨r,hr,_,yr⟩ := yp
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hy hy yy) ce ((am_zero w pq).mpr (.inr qo))
  have qp := aq_comm w pq (cd_axis w hq)
  obtain ⟨a,ha,h2⟩ := cd_mul w hh hh
  obtain ⟨u,ae⟩ := plus a e
  obtain ⟨b,_,r2⟩ := cd_mul w hr hr
  obtain ⟨v,be⟩ := plus b e
  obtain ⟨m,hm'⟩ := plus h y
  have hm := count_add w hh hy hm'
  obtain ⟨i,_,qm⟩ := cd_mul w hq hm
  obtain ⟨f',_,hy'⟩ := cd_mul w hh hy
  obtain ⟨w',_,hq'⟩ := cd_mul w hh hq
  obtain ⟨l,_,yq⟩ := cd_mul w hy hq
  have av := ag_distrib w (an_swap w qh) h2 hq' hy'
  have fl := ag_distrib w (an_swap w qh) (aq_comm w hy' (cd_axis w hy)) yq yy
  have vl := ad_right w group hm' hq' yq (aq_comm w qm (cd_axis w hm))
  have ui := bezout_translate w (az_rotate w av vl fl) (an_swap w ae) (an_swap w ce)
  obtain ⟨k,hk,qk⟩ := cd_diff w hq (rc_succ ha ae) ⟨m,hm,qm⟩ ⟨p,hp,qp⟩ (an_swap w ui)
  obtain ⟨j,mk⟩ := plus m k
  obtain ⟨z,_,qj⟩ := cd_mul w hq (count_add w hm hk mk)
  have jp := (am_cancel w nq qj qp).mpr (group.single (ag_distrib w mk qm qk qj) (an_swap w ui))
  have mp := (ag_rows w am_refl am_refl jp).mp mk
  obtain ⟨d,hk'⟩ := plus h k
  have dr := group.cancel (az_rotate w (an_swap w hm') hk' mp) yr am_refl
  have kr := (ag_rows w am_refl am_refl dr).mp hk'
  obtain ⟨t,rq⟩ := plus r q
  have ky := az_rotate w (an_swap w kr) (an_swap w qh) rq
  obtain ⟨i',_,yr'⟩ := cd_mul w hy hr
  obtain ⟨x,_,py⟩ := cd_mul w hp hy
  obtain ⟨v',_,pr⟩ := cd_mul w hp hr
  have ci := ad_right w group yr yy (aq_comm w yr' (cd_axis w hr)) py
  have ib := ad_right w group yr yr' r2 pr
  obtain ⟨s',_,pt⟩ := cd_mul w hp (count_add w hr hq rq)
  have sv := an_swap w (ag_distrib w rq pr pq pt)
  have xv := raq_medial w ce ib ci (an_swap w be) sv
  obtain ⟨d',_,pk⟩ := cd_mul w hp hk
  have xd := ag_distrib w (an_swap w ky) py pk pt
  exact ⟨h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,
    am_move w pk am_refl am_refl (group.cancel xd xv am_refl)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For an even input, both factors and both gaps are odd. The
    residual gap k is even because qk is the norm of an odd input. -/
theorem op_mirror_pair_parity (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (pq : am_mul Q e o p q s)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k)
    (qh : IntrinsicSum Q q h y) (yr : IntrinsicSum Q y r p)
    (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u) (qk : am_mul Q e o q k u) :
    (¬ CountDvd Q e o d q) ∧ (¬ CountDvd Q e o d p) ∧
      (¬ CountDvd Q e o d h) ∧ (¬ CountDvd Q e o d r) ∧ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  have os : ¬ CountDvd Q e o d s := by
    intro ds
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dy ⟨y,hy,yy⟩) ds ce
    exact pd.2.2.1 (factor_one w hd hj dj).1
  have oq : ¬ CountDvd Q e o d q :=
    fun dq => os (cd_trans w dq ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => os (cd_trans w dp ⟨q,hq,pq⟩)
  have oh : ¬ CountDvd Q e o d h := fun dh => oq (cd_diff w hd hq dh dy (an_swap w qh))
  have du := (op_square_odd w two hh oh h2 ae).1
  exact ⟨oq,op',oh,fun dr => op' (cd_add w dy dr yr),
    (count_euclid w pd hq hk qk du).resolve_left oq⟩

/-- A square plus one never contains a second factor of two. -/
theorem op_mirror_pair_once (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hh : rc_count Q e o h) (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u) :
    ¬ CountDvd Q e o l u := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  intro lu
  rcases count_square_mod_four w two three four hh h2 with ao|one
  · have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have ue := residue_add_right w hl nl ao (count_one w) ae oe
    have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
    exact fixed_small_nonmultiple w hl nl (count_one w) (am_one_live w) el
      (residue_dvd_transport w hl ue lu)
  have ud := residue_add_right w hl nl one (count_one w) ae two
  have dl : Smaller Q e o d l := ⟨d,hd,nd,az_rotate w three two four⟩
  exact fixed_small_nonmultiple w hl nl hd nd dl (residue_dvd_transport w hl ud lu)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Each even divisor k of h² + 1 is two or at least ten. Any prime
    dividing its half is distinct from two and congruent to one
    modulo four, so the half is either one or at least five. -/
theorem op_mirror_pair_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e m) (ten : IntrinsicSum Q m m n)
    (hh : rc_count Q e o h) (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u)
    (dk : CountDvd Q e o d k) (ku : CountDvd Q e o k u) :
    SameRow Q k d ∨ Within Q e o n k := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hm := rc_succ hl five
  obtain ⟨j,hj,dj⟩ := dk
  rcases hs_row_cases w j e with je|ne
  · exact .inl (am_congr w dj (am_one_right w (cd_axis w hd)) am_refl je)
  have ju := cd_trans w (show CountDvd Q e o j k from
    ⟨d,hd,aq_comm w dj (cd_axis w hj)⟩) ku
  have nj : ¬ SameRow Q j o := by
    obtain ⟨z,_,jz⟩ := ju
    exact fun jo => roc_live w (count_mul w hh hh h2) ae ((am_zero w jz).mpr (.inl jo))
  obtain ⟨p,hp,pj⟩ := count_prime_factor w hj nj ne
  have root : TurnRoot Q e o p := ⟨h,a,u,hh,h2,ae,cd_trans w pj ju⟩
  have pd : ¬ SameRow Q p d := by
    intro eq
    obtain ⟨z,hz,dz⟩ := cd_move w pj eq am_refl
    exact op_mirror_pair_once w two three four hh h2 ae
      (cd_trans w ⟨z,hz,am_compose w (op_four w two three four) dz dj⟩ ku)
  have pe := ((count_prime_root_iff w hp two three four).mp root).resolve_left pd
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨i,x,hi,li,xe⟩ := (count_class_quotient w hl nl (count_one w) el).mp pe
  have nx : ¬ SameRow Q x o := fun xo =>
    hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  have lx := divisor_within w hl nx ⟨i,hi,li⟩
  have mp := (op_shift w (an_swap w five) (an_swap w xe)).mpr lx
  have mj := within_trans w mp (divisor_within w hp.1 nj pj)
  obtain ⟨g,_,dm⟩ := cd_mul w hd hm
  have gn := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dm) ten
  exact .inr (op_within_mul w hd mj (am_move w dm am_refl am_refl gn) dj)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Remove one unit from both readings. The gap stays a multiple
    of the modulus in either order. -/
theorem op_residue_back (w : rw_marked Q e o f M D P) (hq : rc_count Q e o q)
    (nq : ¬ SameRow Q q o) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e a) (ye : IntrinsicSum Q y e b)
    (ab : CongruentCount Q e o q a b) : CongruentCount Q e o q x y := by
  rcases rc_distance w hx hy with ⟨v,hv,xv|yv⟩
  · obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq hv
      (bezout_translate w xv (an_swap w xe) (an_swap w ye)) ab
    exact residue_add_multiple w hx hq nq hk qk xv
  obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq hv
    (bezout_translate w yv (an_swap w ye) (an_swap w xe)) (residue_symm ab)
  exact residue_symm (residue_add_multiple w hy hq nq hk qk yv)

/-- Remove each possible unit step from the remainder bound at five. -/
theorem op_five_residue (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) :
    CountDvd Q e o q x ∨ CongruentCount Q e o q x e ∨ CongruentCount Q e o q x d ∨
      CongruentCount Q e o q x t ∨ CongruentCount Q e o q x l := by
  have hq := op_five_prime w two three four five
  obtain ⟨i,r,hi,hr,⟨v,hv,nv,rv⟩,m,qi,mr⟩ := residue_exists w hx hq.1 hq.2.1
  have xr := residue_symm (residue_add_multiple w hr hq.1 hq.2.1 hi qi (an_swap w mr))
  have move : ∀ y, SameRow Q r y → CongruentCount Q e o q x y :=
    fun _ ry => residue_trans w hq.1 xr (residue_of_row w hq.1 hq.2.1 hr ry)
  obtain ⟨g,hg,gv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨u,rg⟩ := (an_group w).reversible.toProbeSum.total r g
  have ul := rc_injective w ((rc_add_step w gv rg).mp rv) five am_refl
  have rl : Within Q e o r l := ⟨g,hg,(ag_rows w am_refl am_refl ul).mp rg⟩
  rcases odd_upper w four rl with rt|eq
  · rcases odd_upper w three rt with rd|eq
    · rcases odd_upper w two rd with ⟨y,hy,ry⟩|eq
      · rcases count_partition w hr hy ry with ⟨ro,_⟩|⟨re,_⟩
        · exact .inl (residue_zero_dvd w hq.1 (move o ro))
        exact .inr (.inl (move e re))
      exact .inr (.inr (.inl (move d eq)))
    exact .inr (.inr (.inr (.inl (move t eq))))
  exact .inr (.inr (.inr (.inr (move l eq))))

/-- Squaring identifies the classes one and four, and two and three. -/
theorem op_five_square (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) :
    CountDvd Q e o q a ∨ CongruentCount Q e o q a e ∨ CongruentCount Q e o q a l := by
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  rcases op_five_residue w two three four five hx with qx|xe|xd|xt|xl
  · exact .inl (cd_trans w qx ⟨x,hx,xx⟩)
  · exact .inr (.inl (residue_mul w hq.1 hq.2.1 xe xe xx am_one_left))
  · exact .inr (.inr (residue_mul w hq.1 hq.2.1 xd xd xx (op_four w two three four)))
  · obtain ⟨m,_,dt⟩ := cd_mul w hd ht
    obtain ⟨n,_,tt⟩ := cd_mul w ht ht
    have six := ad_right w (an_group w) two am_one_left am_one_left dt
    have qe := bezout_translate w three (az_rotate w four two five) six
    have ql := az_rotate w qe (an_swap w four) (ad_right w (an_group w) three dt am_one_left tt)
    have ln := residue_add_multiple w (rc_succ ht four) hq.1 hq.2.1 (count_one w)
      (am_one_right w (cd_axis w hq.1)) (an_swap w ql)
    exact .inr (.inr (residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 xt xt xx tt)
      (residue_symm ln)))
  obtain ⟨u,xu⟩ := (an_group w).reversible.toProbeSum.total x e
  have uq := residue_add_right w hq.1 hq.2.1 xl (count_one w) xu five
  have qu := residue_dvd_transport w hq.1 (residue_symm uq) (cd_self w hq.1)
  exact .inr (.inl (op_negate_mul w hq hx hx xu xu qu qu xx))

/-- In the fourth class, twice p minus one would be in the second
    class. No square has that residue. -/
theorem op_five_no_square (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (pl : CongruentCount Q e o q p l) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pp : IntrinsicSum Q p p b) :
    False := by
  have hq := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  obtain ⟨u,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have tq := az_rotate w four (an_swap w five) ll
  have tu := residue_add_multiple w ht hq.1 hq.2.1 one (am_one_right w (cd_axis w hq.1)) tq
  have bt := residue_trans w hq.1 (residue_add w hq.1 hq.2.1 pl pl pp ll) (residue_symm tu)
  have ad := op_residue_back w hq.1 hq.2.1 (count_mul w hx hx xx) hd ae three bt
  have miss : ¬ CountDvd Q e o q d := fun qd => read_no_back w
    ⟨t,ht,roc_live w hd three,az_rotate w (az_rotate w three two four) three five⟩
    (divisor_within w hq.1 (roc_live w one two) qd)
  rcases op_five_square w two three four five hx xx with qa|ae'|al
  · exact miss (residue_dvd_transport w hq.1 ad qa)
  · obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq.1 one two
      (residue_trans w hq.1 (residue_symm ae') ad)
    exact hq.2.2.1 (factor_one w hq.1 hk qk).1
  exact miss (residue_gap_dvd w hq.1 hd (az_rotate w three two four)
    (residue_trans w hq.1 (residue_symm ad) al))

/-- The predecessor of a product of consecutive counts has class one,
    four or zero. Only the second class of the input supplies five. -/
theorem op_five_value (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e y) (xy : am_mul Q e o x y z)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e z) :
    (CongruentCount Q e o q s e ∨ CongruentCount Q e o q s l ∨ CountDvd Q e o q s) ∧
      (CountDvd Q e o q s → CongruentCount Q e o q x d) := by
  have hq := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hy := rc_succ hx xe
  have oneCase : CongruentCount Q e o q z d →
      CongruentCount Q e o q s e ∧ ¬ CountDvd Q e o q s := by
    intro zd
    have same := op_residue_back w hq.1 hq.2.1 hs one se two zd
    refine ⟨same,?_⟩
    intro qs
    obtain ⟨k,hk,qk⟩ := residue_dvd_transport w hq.1 same qs
    exact hq.2.2.1 (factor_one w hq.1 hk qk).1
  have fourCase : CountDvd Q e o q z →
      CongruentCount Q e o q s l ∧ ¬ CountDvd Q e o q s := by
    rintro ⟨k,hk,qk⟩
    obtain ⟨u,sq⟩ := (an_group w).reversible.toProbeSum.total s q
    have zl := bezout_translate w (an_swap w five) se sq
    have su := residue_add_multiple w hs hq.1 hq.2.1 one (am_one_right w (cd_axis w hq.1)) sq
    have lu := residue_add_multiple w hl hq.1 hq.2.1 hk qk (an_swap w zl)
    refine ⟨residue_trans w hq.1 su (residue_symm lu),?_⟩
    intro qs
    obtain ⟨v,hv,qv⟩ := cd_diff w hq.1 one qs ⟨k,hk,qk⟩ se
    exact hq.2.2.1 (factor_one w hq.1 hv qv).1
  obtain ⟨m,_,dt⟩ := cd_mul w hd ht
  have six := ad_right w (an_group w) two am_one_left am_one_left dt
  have qe := bezout_translate w three (az_rotate w four two five) six
  have em := residue_add_multiple w one hq.1 hq.2.1 one
    (am_one_right w (cd_axis w hq.1)) (an_swap w qe)
  rcases op_five_residue w two three four five hx with qx|xe'|xd|xt|xl
  · obtain ⟨sl,miss⟩ := fourCase (cd_trans w qx ⟨y,hy,xy⟩)
    exact ⟨.inr (.inl sl),fun qs => (miss qs).elim⟩
  · have yd := residue_add_right w hq.1 hq.2.1 xe' one xe two
    obtain ⟨same,miss⟩ := oneCase (residue_mul w hq.1 hq.2.1 xe' yd xy am_one_left)
    exact ⟨.inl same,fun qs => (miss qs).elim⟩
  · have yt := residue_add_right w hq.1 hq.2.1 xd one xe three
    have ez := residue_trans w hq.1 em (residue_symm (residue_mul w hq.1 hq.2.1 xd yt xy dt))
    exact ⟨.inr (.inr (residue_gap_dvd w hq.1 hs (an_swap w se) ez)),fun _ => xd⟩
  · have yl := residue_add_right w hq.1 hq.2.1 xt one xe four
    obtain ⟨n,_,lt⟩ := cd_mul w hl ht
    have mm := ad_right w (an_group w) (az_rotate w three two four) dt dt lt
    have zn := residue_mul w hq.1 hq.2.1 xt yl xy (aq_comm w lt (cd_axis w ht))
    have dn := residue_add w hq.1 hq.2.1 em em two mm
    obtain ⟨same,miss⟩ := oneCase (residue_trans w hq.1 zn (residue_symm dn))
    exact ⟨.inl same,fun qs => (miss qs).elim⟩
  have yq := residue_add_right w hq.1 hq.2.1 xl one xe five
  have qy := residue_dvd_transport w hq.1 (residue_symm yq) (cd_self w hq.1)
  obtain ⟨sl,miss⟩ := fourCase (cd_trans w qy ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩)
  exact ⟨.inr (.inl sl),fun qs => (miss qs).elim⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two consecutive products have a common translate when
    x+y+1=g. Adding gy to the first gives the second plus gx. -/
theorem op_five_mirror (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e z) (ye : IntrinsicSum Q y e l) (zy : IntrinsicSum Q z y g)
    (xz : am_mul Q e o x z a) (yl : am_mul Q e o y l b) :
    CongruentCount Q e o g b a := by
  obtain ⟨h,_,xy⟩ := cd_mul w hx hy
  obtain ⟨r,_,gx⟩ := cd_mul w hg hx
  obtain ⟨s,_,gy⟩ := cd_mul w hg hy
  have ah := ag_distrib w zy xz xy (aq_comm w gx (cd_axis w hx))
  have hb := ad_right w (an_group w) (az_rotate w xe (an_swap w ye) zy)
    xy (aq_comm w yl (cd_axis w (rc_succ hy ye))) gy
  obtain ⟨i,as'⟩ := (an_group w).reversible.toProbeSum.total a s
  have rb := bezout_translate w hb ah as'
  exact residue_trans w hg
    (residue_add_multiple w (count_mul w hy (rc_succ hy ye) yl) hg ng hx gx (an_swap w rb))
    (residue_symm (residue_add_multiple w (count_mul w hx (rc_succ hx xe) xz) hg ng hy gy as'))

/-- A consecutive product agreeing with the unit modulo a nonunit
    is nonzero. Its predecessor cannot vanish either, since both
    factors of the unit would have to be the unit. -/
theorem op_five_before (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ne : ¬ SameRow Q g e)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z)
    (xz : am_mul Q e o x z a) (ae : CongruentCount Q e o g a e) :
    ∃ b, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q b e a ∧ CountDvd Q e o g b := by
  have hz := rc_succ hx xe
  have na : ¬ SameRow Q a o := by
    intro ao
    obtain ⟨k,hk,gk⟩ := residue_dvd_transport w hg ae (cd_zero w hg ao)
    exact ne (factor_one w hg hk gk).1
  obtain ⟨b,hb,be⟩ := (rc_cases (count_mul w hx hz xz)).resolve_left na
  refine ⟨b,hb,?_,be,residue_gap_dvd w hg hb (an_swap w be) (residue_symm ae)⟩
  intro bo
  have ea := (rc_add_zero w bo).mp (an_swap w be)
  have ze := (factor_one w hx hz (am_move w xz am_refl am_refl (am_rev ea))).2
  have xo := rc_injective w xe ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ze
  exact na ((am_zero w xz).mpr (.inl xo))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reduce x below g and compare the reflected input. If five divided
    both predecessors, both inputs would agree with two modulo five,
    forcing their sum plus one, g, to be a multiple of five. -/
theorem op_five_reduce (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (ne : ¬ SameRow Q g e)
    (miss : ¬ CountDvd Q e o q g) (hx : rc_count Q e o x)
    (xe : IntrinsicSum Q x e z) (xz : am_mul Q e o x z a)
    (_hs : rc_count Q e o s) (se : IntrinsicSum Q s e a) (gs : CountDvd Q e o g s) :
    ∃ y l r b, rc_count Q e o y ∧ IntrinsicSum Q y e l ∧ Within Q e o l g ∧
      am_mul Q e o y l r ∧ rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q b e r ∧
      CountDvd Q e o g b ∧ ¬ CountDvd Q e o q b := by
  have hq := op_five_prime w two three four five
  obtain ⟨j,hj,gj⟩ := gs
  have ae := residue_symm (residue_add_multiple w (count_one w) hg ng hj gj (an_swap w se))
  obtain ⟨k,y,hk,hy,⟨u,hu,nu,yu⟩,m,gk,my⟩ := residue_exists w hx hg ng
  obtain ⟨v,hv,vu⟩ := (rc_cases hu).resolve_left nu
  obtain ⟨i,yi⟩ := (an_group w).reversible.toProbeSum.total y e
  have iv := bezout_translate w (an_swap w vu) yi yu
  obtain ⟨r,_,yr⟩ := cd_mul w hy (rc_succ hy yi)
  have yx := residue_add_multiple w hy hg ng hk gk (an_swap w my)
  have iz := residue_add_right w hg ng yx (count_one w) yi xe
  have re := residue_trans w hg (residue_mul w hg ng yx iz yr xz) ae
  obtain ⟨b,hb,nb,be,gb⟩ := op_five_before w hg ne hy yi yr re
  rcases cd_decide w hq.1 hb with qb|free
  · obtain ⟨n,_,vn⟩ := cd_mul w hv hu
    have hit := residue_trans w hg (op_five_mirror w hg ng hy hv yi vu iv yr vn) re
    obtain ⟨c,hc,nc,ce,gc⟩ := op_five_before w hg ne hv vu vn hit
    refine ⟨v,u,n,c,hv,vu,⟨y,hy,an_swap w yu⟩,vn,hc,nc,ce,gc,?_⟩
    intro qc
    have yd := (op_five_value w two three four five hy yi yr hb be).2 qb
    have vd := (op_five_value w two three four five hv vu vn hc ce).2 qc
    have it := residue_add_right w hq.1 hq.2.1 yd (count_one w) yi three
    have gq := residue_add w hq.1 hq.2.1 it vd iv (az_rotate w four two five)
    exact miss (residue_dvd_transport w hq.1 (residue_symm gq) (cd_self w hq.1))
  exact ⟨y,i,r,b,hy,yi,⟨v,hv,iv⟩,yr,hb,nb,be,gb,free⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For a divisor g missed by five, reduce to a positive predecessor
    b = gv also missed by five. Descent gives v² congruent to one,
    so g agrees with bv and has class one or four. -/
theorem op_five_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (miss : ¬ CountDvd Q e o q g)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z) (xz : am_mul Q e o x z a)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e a) (gs : CountDvd Q e o g s) :
    CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l := by
  have hq := op_five_prime w two three four five
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  obtain ⟨u,_,ll⟩ := cd_mul w hl hl
  have ue := op_negate_mul w hq hl hl five five (cd_self w hq.1) (cd_self w hq.1) ll
  refine row_count_descent w (fun g => ∀ x z a s, (¬ SameRow Q g o) → (¬ CountDvd Q e o q g) →
    rc_count Q e o x → IntrinsicSum Q x e z → am_mul Q e o x z a →
    rc_count Q e o s → IntrinsicSum Q s e a → CountDvd Q e o g s →
    CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l)
    ?_ hg x z a s ng miss hx xe xz hs se gs
  intro g hg ih x z a s ng miss hx xe xz hs se gs
  rcases hs_row_cases w g e with ge|ne
  · exact .inl (residue_of_row w hq.1 hq.2.1 hg ge)
  obtain ⟨y,i,r,b,hy,yi,ig,yr,hb,nb,be,⟨v,hv,gv⟩,free⟩ :=
    op_five_reduce w two three four five hg ng ne miss hx xe xz hs se gs
  have drop : Smaller Q e o v g := by
    apply (op_bound w hg hv).resolve_left
    intro le
    obtain ⟨p,_,gy⟩ := cd_mul w hg hy
    have rp := op_within_mul w hy ig yr (aq_comm w gy (cd_axis w hy))
    have yv := within_trans w (show Within Q e o y i from ⟨e,count_one w,yi⟩) (within_trans w ig le)
    exact read_no_back w ⟨e,count_one w,am_one_live w,be⟩
      (within_trans w rp (op_within_mul w hg yv gy gv))
  have vg := aq_comm w gv (cd_axis w hv)
  have nv : ¬ SameRow Q v o := fun vo => nb ((am_zero w gv).mpr (.inr vo))
  have absent : ¬ CountDvd Q e o q v := fun qv => free (cd_trans w qv ⟨g,hg,vg⟩)
  have sign := ih v hv drop y i r b nv absent hy yi yr hb be ⟨g,hg,vg⟩
  obtain ⟨m,hm,vv⟩ := cd_mul w hv hv
  have me : CongruentCount Q e o q m e := by
    rcases sign with ve|vl
    · exact residue_mul w hq.1 hq.2.1 ve ve vv am_one_left
    exact residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 vl vl vv ll) ue
  obtain ⟨n,_,bv⟩ := cd_mul w hb hv
  have mg := aq_comm w (op_reassociate w gv vv bv) (cd_axis w hm)
  have gn := residue_symm (residue_mul_right w hq.1 hq.2.1 me hg mg am_one_left)
  rcases (op_five_value w two three four five hy yi yr hb be).1 with unit|last|qb
  · have gv' := residue_trans w hq.1 gn (residue_mul_right w hq.1 hq.2.1 unit hv bv am_one_left)
    rcases sign with ve|vl
    · exact .inl (residue_trans w hq.1 gv' ve)
    exact .inr (residue_trans w hq.1 gv' vl)
  · rcases sign with ve|vl
    · exact .inr (residue_trans w hq.1 gn
        (residue_mul w hq.1 hq.2.1 last ve bv (am_one_right w (cd_axis w hl))))
    exact .inl (residue_trans w hq.1 gn
      (residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 last vl bv ll) ue))
  exact (free qb).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For b = n² + 1 and c = b + 1, take s = b² + n². Now s + 1 = bc
    and (nc)² + c = b²c. Cancelling b gives (nc)² + 1 = bs. -/
theorem op_five_identity (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    :
    ∃ a b c s y u v, am_mul Q e o n n a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e c ∧
      rc_count Q e o s ∧ IntrinsicSum Q s e u ∧ am_mul Q e o b c u ∧
      am_mul Q e o n c y ∧ am_mul Q e o y y v ∧
      ∃ z, IntrinsicSum Q v e z ∧ am_mul Q e o b s z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨a,ha,n2⟩ := cd_mul w hn hn
  obtain ⟨b,ae⟩ := plus a e
  obtain ⟨c,be⟩ := plus b e
  have hb := rc_succ ha ae
  have hc := rc_succ hb be
  have unit := am_one_right w (cd_axis w hb)
  obtain ⟨i,hi,bb⟩ := cd_mul w hb hb
  obtain ⟨s,ia⟩ := plus i a
  have hs := count_add w hi ha ia
  obtain ⟨u,hu,bc⟩ := cd_mul w hb hc
  have se := bezout_translate w ae ia (ag_distrib w be bb unit bc)
  obtain ⟨y,hy,nc⟩ := cd_mul w hn hc
  obtain ⟨v,_,yy⟩ := cd_mul w hy hy
  obtain ⟨j,_,ny⟩ := cd_mul w hn hy
  have ac := am_compose w n2 nc ny
  have jc := am_compose w (aq_comm w ny (cd_axis w hy)) nc yy
  obtain ⟨x,_,ba⟩ := cd_mul w hb ha
  have xa := ad_right w law be ba am_one_left (aq_comm w ac (cd_axis w hc))
  have je := bezout_translate w ae xa (ag_distrib w ae ba unit bb)
  obtain ⟨t,_,bu⟩ := cd_mul w hb hu
  have vc := ad_right w law je jc am_one_left (am_compose w bb bc bu)
  obtain ⟨z,ve⟩ := plus v e
  have zb := bezout_translate w (an_swap w be) ve vc
  obtain ⟨r,_,bs⟩ := cd_mul w hb hs
  have rb := ag_distrib w se bs unit bu
  exact ⟨a,b,c,s,y,u,v,n2,ae,be,hs,se,bc,nc,yy,z,ve,
    am_move w bs am_refl am_refl (law.cancel (an_swap w rb) (an_swap w zb) am_refl)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Follow the prime factors of a consecutive product's predecessor.
    Until a factor of class four appears, the product stays in class one. -/
theorem op_five_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e y) (xy : am_mul Q e o x y z)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e z) (sl : CongruentCount Q e o q s l) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p s ∧ CongruentCount Q e o q p l := by
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have free : ¬ CountDvd Q e o q s := fun qs =>
    fixed_small_nonmultiple w hq.1 hq.2.1 (rc_succ ht four) (roc_live w ht four)
      ⟨e,count_one w,am_one_live w,five⟩ (residue_dvd_transport w hq.1 sl qs)
  have ns : ¬ SameRow Q s o := fun so => free (cd_zero w hq.1 so)
  have scan := count_prime_induction w hs ns (fun a => CountDvd Q e o a s →
    CongruentCount Q e o q a e ∨
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p s ∧ CongruentCount Q e o q p l)
    (fun _ ae _ => .inl (residue_of_row w hq.1 hq.2.1 (count_move w (count_one w) (am_rev ae)) ae))
    (by
      intro p a b hp ha _ ih pa bs
      have ps := cd_trans w (show CountDvd Q e o p b from ⟨a,ha,pa⟩) bs
      have miss : ¬ CountDvd Q e o q p := fun qp => free (cd_trans w qp ps)
      rcases op_five_class w two three four five hp.1 hp.2.1 miss hx xe xy hs se ps with pe|pl
      · rcases ih (cd_trans w ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩ bs) with ae|found
        · exact .inl (residue_mul w hq.1 hq.2.1 pe ae pa am_one_left)
        exact .inr found
      exact .inr ⟨p,hp,ps,pl⟩)
  apply (scan (cd_self w hs)).resolve_left
  intro unit
  have el := residue_trans w hq.1 (residue_symm unit) sl
  exact fixed_small_nonmultiple w hq.1 hq.2.1 ht (roc_live w hd three)
    ⟨d,hd,roc_live w (count_one w) two,az_rotate w four two five⟩
    (residue_gap_dvd w hq.1 ht (an_swap w four) el)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Obtain a prime above any bound in the class of four modulo
    five with a root of minus one. Choose n in the class of two
    and exclude small primes from the norm of n times (n² + 2). -/
theorem op_five_outside (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hm : rc_count Q e o m) :
    ∃ p, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      CongruentCount Q e o q p l ∧ TurnRoot Q e o p := by
  have prime := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨n,hn,_,_,nd,all⟩ := op_match w prime.1 prime.2.1 hm hd
  obtain ⟨a,b,c,s,y,u,v,n2,ae,be,hs,se,bc,nc,yy,z,ve,bs⟩ := op_five_identity w hn
  have hb := rc_succ (count_mul w hn hn n2) ae
  have hc := rc_succ hb be
  have hy := count_mul w hn hc nc
  have al := residue_mul w prime.1 prime.2.1 nd nd n2 (op_four w two three four)
  have bq := residue_add_right w prime.1 prime.2.1 al one ae five
  have qb := residue_dvd_transport w prime.1 (residue_symm bq) (cd_self w prime.1)
  obtain ⟨j,hj,qj⟩ := cd_trans w qb (show CountDvd Q e o b u from ⟨c,hc,bc⟩)
  obtain ⟨r,sq⟩ := (an_group w).reversible.toProbeSum.total s q
  have ul := bezout_translate w (an_swap w five) se sq
  have sr := residue_add_multiple w hs prime.1 prime.2.1 one (am_one_right w (cd_axis w prime.1)) sq
  have lr := residue_add_multiple w hl prime.1 prime.2.1 hj qj (an_swap w ul)
  obtain ⟨p,hp,ps,pl⟩ := op_five_factor w two three four five hb be bc hs se
    (residue_trans w prime.1 sr (residue_symm lr))
  have pz := cd_trans w ps (show CountDvd Q e o s z from ⟨b,hb,aq_comm w bs (cd_axis w hs)⟩)
  refine ⟨p,hp,(op_bound w hp.1 hm).resolve_left ?_,pl,y,v,z,hy,yy,ve,pz⟩
  intro pm
  have miss : ¬ CountDvd Q e o p q := by
    rintro ⟨i,hi,pi⟩
    have ie := (prime.2.2.2 p i hp.1 hi pi).resolve_left hp.2.2.1
    have qp := am_congr w pi (am_one_right w (cd_axis w hp.1)) am_refl ie
    exact fixed_small_nonmultiple w prime.1 prime.2.1 hl (roc_live w ht four)
      ⟨e,one,am_one_live w,five⟩
      (residue_dvd_transport w prime.1 pl (cd_move w (cd_self w prime.1) am_refl qp))
  have py := cd_trans w (all p hp pm miss) (show CountDvd Q e o n y from ⟨c,hc,nc⟩)
  have pv := cd_trans w py (show CountDvd Q e o y v from ⟨y,hy,yy⟩)
  obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 one pv pz ve
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If the quotient were one, the input square would be congruent to
    three modulo five. Its three possible classes all exclude this. -/
theorem op_five_nonunit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (pl : CongruentCount Q e o g p l) (pq : am_mul Q e o p q s) : ¬ SameRow Q q e := by
  intro qe
  have hg := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have sp := am_congr w pq (am_one_right w (ad_axis w pq)) am_refl qe
  have cp := (ag_rows w am_refl am_refl sp).mp ce
  have ct := op_residue_back w hg.1 hg.2.1 (count_mul w hy hy yy) ht cp four pl
  have tg := az_rotate w four two five
  rcases op_five_square w two three four five hy yy with gc|one'|cl
  · exact fixed_small_nonmultiple w hg.1 hg.2.1 ht (roc_live w hd three)
      ⟨d,hd,roc_live w one two,tg⟩ (residue_dvd_transport w hg.1 ct gc)
  · have et := residue_trans w hg.1 (residue_symm one') ct
    exact fixed_small_nonmultiple w hg.1 hg.2.1 hd (roc_live w one two)
      ⟨t,ht,roc_live w hd three,an_swap w tg⟩ (residue_gap_dvd w hg.1 hd (an_swap w three) et)
  obtain ⟨j,hj,gj⟩ := residue_gap_dvd w hg.1 one four (residue_trans w hg.1 (residue_symm ct) cl)
  exact hg.2.2.1 (factor_one w hg.1 hj gj).1

/-- For a factor in the fourth class modulo five, neither the unit
    quotient nor the residual gap two survives the square tests. -/
theorem op_five_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (ten : IntrinsicSum Q g g i)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (hp : CountPrime Q e o p) (yp : Smaller Q e o y p)
    (pl : CongruentCount Q e o g p l) (hq : rc_count Q e o q)
    (pq : am_mul Q e o p q s) (qy : Within Q e o q y) :
    (¬ SameRow Q q e) ∧ ∃ h r k a b u v,
      rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
      IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a e u ∧ am_mul Q e o q k u ∧
      am_mul Q e o r r b ∧ IntrinsicSum Q b e v ∧ am_mul Q e o p k v ∧
      CountDvd Q e o d k ∧ Within Q e o i k := by
  obtain ⟨h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,pk⟩ :=
    op_mirror_pair w hy hp.1 hq yy ce pq yp qy
  obtain ⟨_,_,_,_,dk⟩ := op_mirror_pair_parity w two hy dy hp.1 hq yy ce pq hh hk qh yr h2 ae qk
  refine ⟨op_five_nonunit w two three four five hy yy ce pl pq,
    h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,pk,dk,?_⟩
  apply (op_mirror_pair_gap w two three four five ten hh h2 ae dk
    ⟨q,hq,aq_comm w qk (cd_axis w hk)⟩).resolve_left
  intro kd
  have unit := am_one_right w (cd_axis w hp.1)
  have pp := ag_distrib w two unit unit (am_move w pk am_refl kd am_refl)
  exact op_five_no_square w two three four five pl hr r2 be pp

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reduce the selected root in the even orientation. Bounding the
    earlier norms keeps the reduced input beyond the original bound. -/
theorem op_five_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hm : rc_count Q e o m) :
    ∃ y c s p q, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o p ∧
      Smaller Q e o y p ∧ CongruentCount Q e o g p l ∧ rc_count Q e o q ∧
      am_mul Q e o p q s ∧ Within Q e o q y ∧ (CountPrime Q e o s ↔ SameRow Q q e) := by
  obtain ⟨h,hh,mm⟩ := cd_mul w hm hm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,he⟩ := plus h e
  obtain ⟨u,je⟩ := plus j e
  obtain ⟨p,hp,up,pl,root⟩ := op_five_outside w two three four five (rc_succ (rc_succ hh he) je)
  have odd : ¬ CountDvd Q e o d p := by
    rintro ⟨v,hv,dv⟩
    have pd := count_prime_even w hp two hv (ad_right w (an_group w) two am_one_left am_one_left dv)
    exact read_no_back w up ⟨h,hh,(ag_rows w (am_rev pd) am_refl am_refl).mp
      (an_swap w (az_rotate w he two je))⟩
  obtain ⟨y,c,s,hy,ny,dy,yp,yy,ce,q,hq,pq⟩ := op_even_root w two hp odd root
  have my : Smaller Q e o m y := by
    apply (op_bound w hy hm).resolve_left
    intro ym
    obtain ⟨v,_,mv⟩ := cd_mul w hm hy
    have self : Within Q e o h h := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have ch := op_target_bound w hy ym yy mv
      (op_target_bound w hm ym (aq_comm w mv (cd_axis w hy)) mm self)
    have sj := (op_shift w (an_swap w ce) (an_swap w he)).mpr ch
    have ps := divisor_within w hp.1 (roc_live w (count_mul w hy hy yy) ce)
      (show CountDvd Q e o p s from ⟨q,hq,pq⟩)
    exact read_no_back w up (within_trans w ps (within_trans w sj ⟨e,count_one w,je⟩))
  obtain ⟨qy,_,_,test⟩ := op_large w hy ny yy ce hp yp hq pq
  exact ⟨y,c,s,p,q,hy,my,dy,yy,ce,hp,yp,pl,hq,pq,qy,test⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two divisors can be multiplied even when they share primes,
    provided the two readings are also multiplied with multiplicity. -/
theorem op_pair_dvd (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (hb : rc_count Q e o b)
    (xa : CountDvd Q e o x a) (yb : CountDvd Q e o y b)
    (xy : am_mul Q e o x y m) (ab : am_mul Q e o a b c) :
    CountDvd Q e o m c := by
  obtain ⟨u,hu,xu⟩ := xa
  obtain ⟨v,hv,yv⟩ := yb
  obtain ⟨n,_,ub⟩ := cd_mul w hu hb
  obtain ⟨j,_,uy⟩ := cd_mul w hu hy
  obtain ⟨k,hk,uv⟩ := cd_mul w hu hv
  have jv := am_compose w uy yv ub
  have yk := op_reassociate w (aq_comm w uy (cd_axis w hy)) uv jv
  exact ⟨k,hk,am_compose w xy yk (op_reassociate w xu ub ab)⟩

end

#print axioms op_five_prime
#print axioms op_within_mul
#print axioms op_reassociate
#print axioms op_square_terms
#print axioms op_mirror_pair
#print axioms op_mirror_pair_parity
#print axioms op_mirror_pair_once
#print axioms op_mirror_pair_gap
#print axioms op_residue_back
#print axioms op_five_residue
#print axioms op_five_square
#print axioms op_five_no_square
#print axioms op_five_value
#print axioms op_five_mirror
#print axioms op_five_before
#print axioms op_five_reduce
#print axioms op_five_class
#print axioms op_five_identity
#print axioms op_five_factor
#print axioms op_five_outside
#print axioms op_five_nonunit
#print axioms op_five_gap
#print axioms op_five_far
#print axioms op_pair_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
