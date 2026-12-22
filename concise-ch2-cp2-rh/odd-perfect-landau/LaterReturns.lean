import BothTables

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

/-- Sum the two gaps on the same comparison rows. -/
theorem op_limit_add (w : rw_marked Q e o f M D P)
    (ax : Within Q e o a x) (by' : Within Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) : Within Q e o c z := by
  obtain ⟨u,hu,au⟩ := ax
  obtain ⟨v,hv,bv⟩ := by'
  obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨t,count_add w hu hv uv,raq_medial w au bv ab uv xy⟩

theorem op_limit_cancel (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ca : am_mul Q e o c a x) (cb : am_mul Q e o c b y)
    (xy : Within Q e o x y) : Within Q e o a b :=
  (op_bound w ha hb).resolve_right fun ba =>
    read_no_back w (op_growth_three_scale w hc nc ba cb ca) xy

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Transfer a strict comparison across a weak one by testing
    the opposite order on the endpoint. -/
theorem op_limit_strict (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (xy : Within Q e o x y) (yz : Smaller Q e o y z) : Smaller Q e o x z :=
  (op_bound w hz hx).resolve_left fun zx => read_no_back w yz (within_trans w zx xy)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Any count dividing the input is missed simultaneously
    by all immediate images containing the returned count. -/
theorem op_column_omit (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (zx : CountDvd Q e o z x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCoprime Q e o z n ∧
    ∀ p A B, pmv_pair Q A B → A e p →
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
      RowMoved Q (rc_count Q e o) A n → ¬ RowMoved Q (rc_count Q e o) A z := by
  have cop : CountCoprime Q e o z n := by
    intro c hc cz cn
    have ca := cd_trans w (cd_trans w cz zx) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
    obtain ⟨j,hj,cj⟩ := cd_diff w hc (count_one w) ca cn ae
    exact (factor_one w hc hj cj).1
  refine ⟨cop,?_⟩
  intro p A B pair ep imm hit az
  have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
  exact hp.2.2.1 (cop p hp.1 ((count_image_action w pair ep z).mp az)
    ((count_image_action w pair ep n).mp hit))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Nine is one step above twice four. -/
theorem op_nona_eight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t n) (dl : am_mul Q e o d l g) : IntrinsicSum Q g e n := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨i,_,dt⟩ := cd_mul w hd ht
  exact bezout_translate w three (ag_distrib w four dt (am_one_right w (cd_axis w hd)) dl)
    (ad_right w (an_group w) three dt am_one_left tt)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A composite norm has a prime factor at most y. Its cofactor
    exceeds y since their product is one step above y squared. -/
theorem op_ahead_split (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (no : ¬ CountPrime Q e o n) :
    ∃ q p, CountPrime Q e o q ∧ rc_count Q e o p ∧ Within Q e o q y ∧
      Smaller Q e o y p ∧ am_mul Q e o q p n := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨z,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  obtain ⟨q,p,_,_,hq,qy,hp,_,qp,_⟩ := (op_dichotomy w hi hy ny yy ce yi).resolve_left no
  refine ⟨q,p,hq,hp,qy,?_,qp⟩
  apply (op_bound w hp hy).resolve_left
  intro py
  obtain ⟨v,_,qv⟩ := cd_mul w hq.1 hy
  have nv := op_within_mul w hq.1 py qp qv
  have vc := op_within_mul w hy qy (aq_comm w qv (cd_axis w hy)) yy
  exact read_no_back w ⟨e,count_one w,am_one_live w,ce⟩ (within_trans w nv vc)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Put j = 2q and k = 3h. If j = k + r with r positive, then
    jp = 8h² + 2 ≤ k² + kr = jk, since kr ≥ k ≥ 2.
    Cancelling the positive j gives the second comparison. -/
theorem op_ahead_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hy : rc_count Q e o y)
    (dh : am_mul Q e o d h y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (hq : rc_count Q e o q) (hp : rc_count Q e o p) (qp : am_mul Q e o q p n)
    (dq : am_mul Q e o d q j) (th : am_mul Q e o t h k) :
    Within Q e o j k ∨ Within Q e o p k := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hj := count_mul w hd hq dq
  have hk := count_mul w ht hh th
  rcases op_bound w hj hk with jk|kj
  · exact .inl jk
  have nj : ¬ SameRow Q j o := fun jo =>
    read_no_back w kj ⟨k,hk,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  obtain ⟨r,hr,nr,kr⟩ := kj
  obtain ⟨m,_,km⟩ := cd_mul w hk hr
  obtain ⟨v,_,kk⟩ := cd_mul w hk hk
  obtain ⟨s,_,ks⟩ := cd_mul w hk hj
  have nk := aq_live w th (roc_live w hd three) nh
  have tk := divisor_within w ht nk ⟨h,hh,th⟩
  have dm := within_trans w (show Within Q e o d t from ⟨e,count_one w,three⟩)
    (within_trans w tk (divisor_within w hk (aq_live w km nk nr) ⟨r,hr,km⟩))
  obtain ⟨l,four⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨a,_,tt⟩ := cd_mul w ht ht
  obtain ⟨b,_,dl⟩ := cd_mul w hd (rc_succ ht four)
  obtain ⟨x,hx,square⟩ := cd_mul w hh hh
  have lx := aq_quad w dh dh (op_four w two three four) square yy
  have ax := aq_quad w th th tt square kk
  have hc := count_mul w hy hy yy
  obtain ⟨u,_,dc⟩ := cd_mul w hd hc
  obtain ⟨z,_,dn⟩ := cd_mul w hd (rc_succ hc ce)
  have uv : Within Q e o u v := ⟨x,hx,ad_right w (an_group w)
    (op_nona_eight w two three four tt dl) (am_compose w dl lx dc) am_one_left ax⟩
  have ud := ag_distrib w ce dc (am_one_right w (cd_axis w hd)) dn
  have zs := op_limit_add w uv dm ud (ag_distrib w kr kk km ks)
  exact .inr (op_limit_cancel w hj nj hp hk (am_compose w dq qp dn)
    (aq_comm w ks (cd_axis w hj)) zs)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reflect y in a counted midpoint p. Every common divisor of p
    and the norm at y survives. The bound p ≤ 3h keeps the new
    even input within twice y, where y = 2h. -/
theorem op_ahead_reflect (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hh : rc_count Q e o h) (hy : rc_count Q e o y) (dh : am_mul Q e o d h y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) (dy : am_mul Q e o d y v)
    (hp : rc_count Q e o p) (yp : Smaller Q e o y p)
    (th : am_mul Q e o t h k) (pk : Within Q e o p k)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ap : CountDvd Q e o a p) (an : CountDvd Q e o a n) :
    ∃ x b z, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧
      Within Q e o x v ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧
      CountDvd Q e o a z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,ni,yi⟩ := yp
  obtain ⟨x,pi⟩ := plus p i
  have hx := count_add w hp hi pi
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  have yj := az_rotate w yi ((ri_double w two).mp di) pi
  have ih := (op_shift w yi (ad_right w law three dh am_one_left th)).mp pk
  have xv := (op_shift w yj ((ri_double w two).mp dy)).mpr (op_within_mul w hd ih di dh)
  obtain ⟨b,_,xx⟩ := cd_mul w hx hx
  obtain ⟨z,be⟩ := plus b e
  refine ⟨x,b,z,hx,cd_add w ⟨h,hh,dh⟩ ⟨i,hi,di⟩ yj,
    ⟨j,hj,aq_live w di (roc_live w (count_one w) two) ni,yj⟩,xv,xx,be,?_⟩
  obtain ⟨l,pp⟩ := plus p p
  have yx := az_rotate w yi (an_swap w pi) pp
  obtain ⟨u,_,yu⟩ := cd_mul w hy hx
  obtain ⟨r,_,yr⟩ := cd_mul w hy hj
  obtain ⟨s,_,xs⟩ := cd_mul w hx hj
  obtain ⟨m,_,lj⟩ := cd_mul w (count_add w hp hp pp) hj
  have cr := ag_distrib w yj yy yr yu
  have us := ag_distrib w yj (aq_comm w yu (cd_axis w hx)) xs xx
  have rs := ad_right w law yx yr xs lj
  have nm := bezout_translate w (az_rotate w cr rs us) (an_swap w ce) (an_swap w be)
  obtain ⟨q,hq,aq⟩ := cd_trans w (cd_add w ap ap pp) ⟨j,hj,lj⟩
  have nz := residue_add_multiple w (rc_succ (count_mul w hy hy yy) ce) ha na hq aq nm
  exact residue_dvd_transport w ha nz an

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every positive even input with composite norm has a later
    even input sharing a prime no farther than twice the input. -/
theorem op_ahead_witness (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (no : ¬ CountPrime Q e o n) :
    ∃ x b z a, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧ Within Q e o x v ∧
      am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧ CountPrime Q e o a ∧
      CountDvd Q e o a n ∧ CountDvd Q e o a z := by
  obtain ⟨q,p,hq,hp,_,yp,qp⟩ := op_ahead_split w hy ny yy ce no
  obtain ⟨h,hh,dh⟩ := id ev
  have nh : ¬ SameRow Q h o := fun ho => ny ((am_zero w dh).mpr (.inr ho))
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have qn : CountDvd Q e o q n := ⟨p,hp,qp⟩
  obtain ⟨j,hj,dq⟩ := cd_mul w hd hq.1
  rcases op_bound w hj hy with jy|yj
  · obtain ⟨x,yj'⟩ := (an_group w).reversible.toProbeSum.total y j
    have hx := count_add w hy hj yj'
    have lt : Smaller Q e o y x := ⟨j,hj,aq_live w dq (roc_live w one two) hq.2.1,yj'⟩
    have xv := (op_shift w yj' ((ri_double w two).mp dy)).mpr jy
    obtain ⟨b,_,xx⟩ := cd_mul w hx hx
    obtain ⟨z,be⟩ := (an_group w).reversible.toProbeSum.total b e
    have yx := residue_add_multiple w hy hq.1 hq.2.1 hd (aq_comm w dq (cd_axis w hq.1)) yj'
    have nz := residue_add_right w hq.1 hq.2.1 (residue_mul w hq.1 hq.2.1 yx yx yy xx) one ce be
    exact ⟨x,b,z,q,hx,cd_add w ev ⟨q,hq.1,dq⟩ yj',lt,xv,xx,be,hq,qn,residue_dvd_transport w hq.1 nz qn⟩
  obtain ⟨k,_,th⟩ := cd_mul w ht hh
  rcases op_ahead_compare w two three hh nh hy dh yy ce hq.1 hp qp dq th with jk|pk
  · obtain ⟨x,b,z,hx,dx,yx,xv,xx,be,qz⟩ :=
      op_ahead_reflect w two three hh hy dh yy ce dy hj yj th jk hq.1 hq.2.1
        ⟨d,hd,aq_comm w dq (cd_axis w hq.1)⟩ qn
    exact ⟨x,b,z,q,hx,dx,yx,xv,xx,be,hq,qn,qz⟩
  have np : ¬ SameRow Q p o := fun po => roc_live w (count_mul w hy hy yy) ce
    ((am_zero w qp).mpr (.inr po))
  have ne : ¬ SameRow Q p e := by
    intro eq
    have ye := divisor_within w one ny (show CountDvd Q e o e y from ⟨y,hy,am_one_left⟩)
    exact read_no_back w yp (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩ ye)
  obtain ⟨a,ha,ap⟩ := count_prime_factor w hp np ne
  have an := cd_trans w ap ⟨q,hq.1,aq_comm w qp (cd_axis w hp)⟩
  obtain ⟨x,b,z,hx,dx,yx,xv,xx,be,az⟩ :=
    op_ahead_reflect w two three hh hy dh yy ce dy hp yp th pk ha.1 ha.2.1 ap an
  exact ⟨x,b,z,a,hx,dx,yx,xv,xx,be,ha,an,az⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Starting strictly after m, scan only the even inputs up to
    a known hit. The first hit has no earlier one in this interval. -/
theorem op_ahead_first (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm' : rc_count Q e o m) (mx : Smaller Q e o m x)
    (hb : rc_count Q e o b) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e s)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) (ps : CountDvd Q e o p s) :
    ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Within Q e o y x ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o q ∧
      CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
      ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t → Smaller Q e o t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v := by
  let Found (n : X) := ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧
    Within Q e o y n ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
    CountPrime Q e o q ∧ CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
    ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t → Smaller Q e o t y →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v
  let Clear (n : X) := ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t →
    Within Q e o t n → am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v
  have self : ∀ y, Within Q e o y y :=
    fun _ => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have scan : Found x ∨ Clear x := by
    refine rc_induct hx (fun n => Found n ∨ Clear n) ?_ ?_
    · intro n no
      right
      rintro t u v ht _ _ ⟨k,hk,tk⟩ tt ue m hm _ ⟨j,hj,mj⟩
      have zo := (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl no).mp tk)).1
      have ev := (rc_add_zero w ((am_zero w tt).mpr (.inl zo))).mp (an_swap w ue)
      exact (factor_one w hm hj (am_move w mj am_refl am_refl (am_rev ev))).1
    intro n y hn ih ny
    rcases ih with ⟨z,c,r,q,hz,dz,mz,zn,zz,ce,hq,qb,qr,prior⟩|prev
    · exact .inl ⟨z,c,r,q,hz,dz,mz,within_trans w zn ⟨e,count_one w,ny⟩,zz,ce,hq,qb,qr,prior⟩
    have extend : (∀ t u v, CountDvd Q e o d t → Smaller Q e o m t → SameRow Q t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) → Clear y := by
      intro last t u v ht dt mt ty tt ue
      rcases odd_upper w ny ty with tn|eq
      · exact prev t u v ht dt mt tn tt ue
      exact last t u v dt mt eq tt ue
    have hy := rc_succ hn ny
    rcases op_bound w hy hm' with ym|my
    · exact .inr (extend (fun _ _ _ _ mt ty =>
        (read_no_back w mt (within_trans w
          ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ty⟩ ym)).elim))
    rcases cd_decide w (rc_succ (count_one w) two) hy with dy|miss
    · obtain ⟨c,hc,yy⟩ := cd_mul w hy hy
      obtain ⟨r,ce⟩ := (an_group w).reversible.toProbeSum.total c e
      obtain ⟨g,gcd⟩ := count_gcd w hb (rc_succ hc ce)
      rcases hs_row_cases w g e with ge|ne
      · right
        apply extend
        intro t u v _ _ ty tt ue m hm mb mv
        have uc := am_congr w tt yy ty ty
        have vr := (an_group w).single ((ag_rows w uc am_refl am_refl).mp ue) ce
        obtain ⟨k,hk,mk⟩ := count_greatest w gcd hm mb (cd_move w mv am_refl vr)
        exact (factor_one w hm hk (am_move w mk am_refl am_refl ge)).1
      have ng : ¬ SameRow Q g o := by
        obtain ⟨_,_,prod⟩ := gcd.2.2.1
        exact fun go => roc_live w hc ce ((am_zero w prod).mpr (.inl go))
      obtain ⟨q,hq,qg⟩ := count_prime_factor w gcd.1 ng ne
      refine .inl ⟨y,c,r,q,hy,dy,my,self y,yy,ce,hq,cd_trans w qg gcd.2.1,
        cd_trans w qg gcd.2.2.1,?_⟩
      intro t u v ht dt mt ty tt ue
      obtain ⟨k,hk,_,tk⟩ := id ty
      have tn := (odd_upper w ny (show Within Q e o t y from ⟨k,hk,tk⟩)).resolve_right
        (fun eq => read_no_back w ty ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
      exact prev t u v ht dt mt tn tt ue
    exact .inr (extend (fun _ _ _ dt _ ty => (miss (cd_move w dt am_refl ty)).elim))
  exact scan.resolve_right (fun clear => hp.2.2.1 (clear x a s hx dx mx (self x) xx ae p hp.1 pb ps))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The first later even input sharing a prime with n. The
    input y fixes the start of the scan, with no prescribed end. -/
def OPAheadNext (Q : X → X → Prop) (e o d y n x : X) : Prop :=
  rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o y x ∧
    (∃ b z p, am_mul Q e o x x b ∧ IntrinsicSum Q b e z ∧ CountPrime Q e o p ∧
      CountDvd Q e o p n ∧ CountDvd Q e o p z) ∧
    ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o y t → Smaller Q e o t x →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o n v

/-- Translating by two copies of the norm gives a witness before
    any distinction between prime and composite is made. -/
theorem op_ahead_next (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n) :
    ∃ x, OPAheadNext Q e o d y n x := by
  have one := count_one w
  have hc := count_mul w hy hy yy
  have hn := rc_succ hc ce
  have nn := roc_live w hc ce
  have ne : ¬ SameRow Q n e := fun eq => aq_live w yy ny ny
    (rc_injective w ce ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  have hd := rc_succ one two
  obtain ⟨j,hj,dn⟩ := cd_mul w hd hn
  obtain ⟨z,yj⟩ := (an_group w).reversible.toProbeSum.total y j
  have hz := count_add w hy hj yj
  have yz : Smaller Q e o y z := ⟨j,hj,aq_live w dn (roc_live w one two) nn,yj⟩
  obtain ⟨a,_,zz⟩ := cd_mul w hz hz
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have eq := residue_add_multiple w hy hn nn hd (aq_comm w dn (cd_axis w hn)) yj
  have nb := residue_add_right w hn nn (residue_mul w hn nn eq eq yy zz) one ce ae
  obtain ⟨x,u,v,q,hx,dx,yx,_,xx,ue,hq,qn,qv,first⟩ :=
    op_ahead_first w two hy yz hn hz (cd_add w dy ⟨n,hn,dn⟩ yj) zz ae hp pn
      (cd_trans w pn (residue_dvd_transport w hn nb (cd_self w hn)))
  exact ⟨x,hx,dx,yx,⟨u,v,q,xx,ue,hq,qn,qv⟩,first⟩

theorem op_ahead_min (w : rw_marked Q e o f M D P)
    (next : OPAheadNext Q e o d y n x) (hz : rc_count Q e o z) (dz : CountDvd Q e o d z)
    (yz : Smaller Q e o y z) (zz : am_mul Q e o z z a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) (pb : CountDvd Q e o p b) :
    Within Q e o x z :=
  (op_bound w next.1 hz).resolve_right fun zx =>
    hp.2.2.1 (next.2.2.2.2 z a b hz dz yz zx zz ae p hp.1 pn pb)

theorem op_ahead_unique (w : rw_marked Q e o f M D P)
    (one : OPAheadNext Q e o d y n x) (other : OPAheadNext Q e o d y n z) :
    SameRow Q x z := by
  obtain ⟨a,b,p,xx,ae,hp,pn,pb⟩ := id one.2.2.2.1
  obtain ⟨A,B,q,zz,be,hq,qn,qb⟩ := id other.2.2.2.1
  exact count_bound_antisymm w
    (op_ahead_min w one other.1 other.2.1 other.2.2.1 zz be hq qn qb)
    (op_ahead_min w other one.1 one.2.1 one.2.2.1 xx ae hp pn pb)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A prime norm can only return by reflection in the norm
    itself. Its first later hit is strictly past the double. -/
theorem op_ahead_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (next : OPAheadNext Q e o d y n x)
    (prime : CountPrime Q e o n) :
    Smaller Q e o v x ∧ ∃ i, IntrinsicSum Q n n i ∧ IntrinsicSum Q x y i := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have odd : ¬ CountDvd Q e o d n := fun hit =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hy ev yy ce).1 d hd (cd_self w hd) hit))
  have hv := count_mul w hd hy dy
  have yc : Within Q e o y c := divisor_within w hy (aq_live w yy ny ny) ⟨y,hy,yy⟩
  have cn : Smaller Q e o c n := ⟨e,one,am_one_live w,ce⟩
  have yn := op_limit_strict w hy prime.1 yc cn
  obtain ⟨z,a,b,i,hz,_,dz,yz,nn,zy,zz,ae,nb,least⟩ :=
    op_next w two prime odd hy ev yn yy ce (cd_self w prime.1)
  have xz := op_ahead_min w next hz dz yz zz ae prime (cd_self w prime.1) nb
  obtain ⟨A,B,p,xx,be,hp,pn,pb⟩ := id next.2.2.2.1
  have np := (hs_row_cases w n p).resolve_right fun diff => op_distinct_free w prime hp diff pn
  have zx := least x A B next.1 next.2.1 next.2.2.1 xx be (cd_move w pb (am_rev np) am_refl)
  have xy := (ag_rows w (count_bound_antisymm w zx xz) am_refl am_refl).mp zy
  have vc := op_within_mul w hy (divisor_within w hd ny ev) (aq_comm w dy (cd_axis w hy)) yy
  have vn := op_limit_strict w hv prime.1 vc cn
  refine ⟨(op_bound w next.1 hv).resolve_left ?_,i,nn,xy⟩
  intro xv
  have yv : Within Q e o y v := ⟨y,hy,(ri_double w two).mp dy⟩
  obtain ⟨j,_,dv⟩ := cd_mul w hd hv
  exact read_no_back w vn (op_limit_cancel w hd nd prime.1 hv ((ri_double w two).mpr nn) dv
    (op_limit_add w xv yv xy ((ri_double w two).mp dv)))

/-- The first later hit has two disjoint ranges. The composite
    direction constructs a hit before applying minimality. -/
theorem op_ahead_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (next : OPAheadNext Q e o d y n x) :
    (CountPrime Q e o n ↔ Smaller Q e o v x) ∧
      ((¬ CountPrime Q e o n) ↔ Within Q e o x v) := by
  have yes := op_ahead_prime w two hy ny ev yy ce dy next
  have back : (¬ CountPrime Q e o n) → Within Q e o x v := by
    intro no
    obtain ⟨z,b,g,p,hz,dz,yz,zv,zz,be,hp,pn,pg⟩ := op_ahead_witness w two three hy ny ev yy ce dy no
    exact within_trans w (op_ahead_min w next hz dz yz zz be hp pn pg) zv
  refine ⟨⟨fun hp => (yes hp).1,?_⟩,back,fun xv hp => read_no_back w (yes hp).1 xv⟩
  intro vx
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨u,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  rcases op_dichotomy w hi hy ny yy ce yi with prime|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,no⟩
  · exact prime
  exact (read_no_back w vx (back no)).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Unbounded prime norms are equivalent to unbounded positive
    even inputs whose first later shared prime occurs beyond
    the double. Existence of the first hit is unconditional. -/
theorem op_ahead_landau (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ y c r v x, rc_count Q e o y ∧ CountDvd Q e o d y ∧
      Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ am_mul Q e o d y v ∧
      OPAheadNext Q e o d y r x ∧ Smaller Q e o v x) := by
  constructor
  · intro many b hb
    have one := count_one w
    have hd := rc_succ one two
    obtain ⟨t,be⟩ := (an_group w).reversible.toProbeSum.total b e
    obtain ⟨y,c,r,hy,ty,yy,ce,prime⟩ := many t (rc_succ hb be)
    have ey := op_limit_strict w one hy ⟨b,hb,an_swap w be⟩ ty
    have ny := op_pow_positive w ey
    have dy := (cd_decide w hd hy).resolve_right fun odd => read_no_back w ey
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hy odd yy ce).2.mp prime)⟩
    obtain ⟨v,_,dv⟩ := cd_mul w hd hy
    obtain ⟨x,next⟩ := op_ahead_next w two hy ny dy yy ce
    exact ⟨y,c,r,v,x,hy,dy,op_limit_strict w hb hy ⟨e,one,be⟩ ty,yy,ce,dv,next,
      (op_ahead_prime w two hy ny dy yy ce dv next prime).1⟩
  intro pass b hb
  obtain ⟨y,c,r,v,x,hy,dy,by',yy,ce,dv,next,vx⟩ := pass b hb
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w by' ⟨b,hb,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  exact ⟨y,c,r,hy,by',yy,ce,(op_ahead_decide w two three hy ny dy yy ce dv next).1.mpr vx⟩

end

#print axioms op_limit_add
#print axioms op_limit_cancel
#print axioms op_limit_strict
#print axioms op_column_omit
#print axioms op_nona_eight
#print axioms op_ahead_split
#print axioms op_ahead_compare
#print axioms op_ahead_reflect
#print axioms op_ahead_witness
#print axioms op_ahead_first
#print axioms OPAheadNext
#print axioms op_ahead_next
#print axioms op_ahead_min
#print axioms op_ahead_unique
#print axioms op_ahead_prime
#print axioms op_ahead_decide
#print axioms op_ahead_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
