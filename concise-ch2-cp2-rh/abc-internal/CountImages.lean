import Basis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i q x y z : X}

/-- Strong induction on counts. If a smaller count has the predecessor's
    row, use the induction hypothesis on every row below it. The predicate
    itself need not be invariant under renaming. -/
theorem row_count_descent (w : rw_marked Q e o f M D P)
    (S : X → Prop) (step : ∀ x, rc_count Q e o x →
      (∀ y, rc_count Q e o y → Smaller Q e o y x → S y) → S x)
    (hx : rc_count Q e o x) : S x := by
  apply step x hx
  refine rc_induct hx (fun n => ∀ y, rc_count Q e o y → Smaller Q e o y n → S y) ?_ ?_
  · rintro n no y hy ⟨v,hv,nv,yv⟩
    have sum := (ag_rows w am_refl am_refl no).mp yv
    exact (nv (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hv) sum).2).elim
  rintro a b _ ih ab y hy ⟨v,hv,nv,yv⟩
  obtain ⟨c,hc,cv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨t,yc⟩ := (an_group w).reversible.toProbeSum.total y c
  have ta := rc_injective w ((rc_add_step w cv yc).mp yv) ab am_refl
  have ya := (ag_rows w am_refl am_refl ta).mp yc
  rcases rc_cases hc with co|⟨d,hd,dc⟩
  · have same : SameRow Q y a := (rc_add_zero w co).mp ya
    apply step y hy
    rintro z hz ⟨u,hu,nu,zu⟩
    exact ih z hz ⟨u,hu,nu,(ag_rows w am_refl am_refl same).mp zu⟩
  refine ih y hy ⟨c,hc,?_,ya⟩
  intro co
  have sum := (ag_rows w am_refl am_refl co).mp dc
  exact am_one_live w (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w (count_one w)) sum).2

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Only counting quotients are admitted. Arithmetic uses comparison rows. -/
def CountDvd (Q : X → X → Prop) (e o d n : X) : Prop :=
  ∃ k, rc_count Q e o k ∧ am_mul Q e o d k n

def CountPrime (Q : X → X → Prop) (e o p : X) : Prop :=
  rc_count Q e o p ∧ (¬ SameRow Q p o) ∧ (¬ SameRow Q p e) ∧
  ∀ x y, rc_count Q e o x → rc_count Q e o y → am_mul Q e o x y p →
    SameRow Q x e ∨ SameRow Q y e

theorem cd_axis (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    Aligned Q e x := am_star_axis w (rc_self w hx)

theorem cd_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) : ∃ z, rc_count Q e o z ∧ am_mul Q e o x y z := by
  obtain ⟨z,xy,_⟩ := am_total w (cd_axis w hx) y
  exact ⟨z,count_mul w hx hy xy,xy⟩

theorem cd_zero (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (xo : SameRow Q x o) : CountDvd Q e o d x :=
  ⟨o,rc_null am_refl,am_move w (am_zero_right w (cd_axis w hd)) am_refl am_refl (am_rev xo)⟩

theorem cd_self (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    CountDvd Q e o x x := ⟨e,count_one w,am_one_right w (cd_axis w hx)⟩

theorem cd_move (w : rw_marked Q e o f M D P) (dvd : CountDvd Q e o x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : CountDvd Q e o a b := by
  obtain ⟨k,hk,xk⟩ := dvd
  exact ⟨k,hk,am_move w xk xa am_refl yb⟩

theorem cd_trans (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (bc : CountDvd Q e o b c) : CountDvd Q e o a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,hz,xy⟩ := cd_mul w hx hy
  obtain ⟨t,az,_⟩ := am_total w (ad_axis w ax) z
  exact ⟨z,hz,am_move w az am_refl am_refl (am_rev (am_assoc w ax xy by' az))⟩

theorem cd_add (w : rw_marked Q e o f M D P) (dx : CountDvd Q e o d x)
    (dy : CountDvd Q e o d y) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d z := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dy
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,dc,_⟩ := am_total w (ad_axis w da) c
  exact ⟨c,count_add w ha hb ab,
    am_move w dc am_refl am_refl ((an_group w).single (ag_distrib w ab da db dc) xy)⟩

/-- Subtract only a known summand. In the reverse quotient order the
    missing summand and the excess multiple must both be zero. -/
theorem cd_diff (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hy : rc_count Q e o y) (dx : CountDvd Q e o d x)
    (dz : CountDvd Q e o d z) (xy : IntrinsicSum Q x y z) : CountDvd Q e o d y := by
  obtain ⟨a,ha,da⟩ := dx
  obtain ⟨b,hb,db⟩ := dz
  have group := an_group w
  rcases rc_distance w ha hb with ⟨c,hc,ac|bc⟩
  · obtain ⟨t,_,dc⟩ := cd_mul w hd hc
    exact ⟨c,hc,am_move w dc am_refl am_refl (group.cancel (ag_distrib w ac da dc db) xy am_refl)⟩
  obtain ⟨t,ht,dc⟩ := cd_mul w hd hc
  obtain ⟨u,yu⟩ := group.reversible.toProbeSum.total y t
  have uo := group.cancel (az_rotate w xy yu (ag_distrib w bc db dc da))
    (group.reversible.toProbeSum.zero (ra_origin w) x).2 am_refl
  exact cd_zero w hd (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w ht)
    ((ag_rows w am_refl am_refl uo).mp yu)).1

/-- Every nontrivial cofactor forces a strict drop on removing it. -/
theorem cd_drop (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (nz : ¬ SameRow Q z o) (xy : am_mul Q e o x y z)
    (ue : ¬ SameRow Q y e) : Smaller Q e o x z := by
  have nx := fun r => nz ((am_zero w xy).mpr (.inl r))
  have ny := fun r => nz ((am_zero w xy).mpr (.inr r))
  obtain ⟨a,ha,ay⟩ := (rc_cases hy).resolve_left ny
  have na : ¬ SameRow Q a o := fun ao => ue (am_rev ((rc_add_zero w ao).mp (an_swap w ay)))
  obtain ⟨t,ht,xa⟩ := cd_mul w hx ha
  exact ⟨t,ht,fun to' => ((am_zero w xa).mp to').elim nx na,
    ag_distrib w (an_swap w ay) (am_one_right w (cd_axis w hx)) xa xy⟩

theorem cd_antisymm (w : rw_marked Q e o f M D P)
    (xy : CountDvd Q e o x y) (yx : CountDvd Q e o y x) : SameRow Q x y := by
  obtain ⟨a,ha,xa⟩ := xy
  obtain ⟨b,hb,yb⟩ := yx
  rcases hs_row_cases w x o with xo|nx
  · exact am_trans xo (am_rev ((am_zero w xa).mpr (.inl xo)))
  obtain ⟨c,_,ab⟩ := cd_mul w ha hb
  obtain ⟨t,xc,_⟩ := am_total w (ad_axis w xa) c
  have unit := am_one_right w (ad_axis w xa)
  have ce := (am_cancel w nx xc unit).mpr (am_rev (am_assoc w xa ab yb xc))
  have ae := (factor_one w ha hb (am_move w ab am_refl am_refl ce)).1
  exact am_congr w unit xa am_refl (am_rev ae)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The gcd also works after simultaneous scaling. This lets us apply
    the Euclidean algorithm to the product test without assuming it. -/
def CountGCD (Q : X → X → Prop) (e o a b d : X) : Prop :=
  rc_count Q e o d ∧ CountDvd Q e o d a ∧ CountDvd Q e o d b ∧
  ∀ c k x y z, rc_count Q e o c → rc_count Q e o k →
    am_mul Q e o k a x → am_mul Q e o k b y → am_mul Q e o k d z →
      CountDvd Q e o c x → CountDvd Q e o c y → CountDvd Q e o c z

theorem count_gcd (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) : ∃ d, CountGCD Q e o a b d := by
  refine row_count_descent w
    (fun n => ∀ m, rc_count Q e o m → ∃ d, CountGCD Q e o m n d) ?_ hb a ha
  intro n hn ih m hm
  rcases hs_row_cases w n o with no|nn
  · refine ⟨m,hm,cd_self w hm,cd_zero w hm no,?_⟩
    intro c k x y z _ _ kx _ kz cx _
    exact cd_move w cx am_refl (am_congr w kx kz am_refl am_refl)
  obtain ⟨q,p,r,t,hq,nq,pr,hr,ht,rt,nt⟩ := count_remainder w hm hn nn
  obtain ⟨d,hd,dn,dr,gen⟩ := ih r hr ⟨t,ht,nt,rt⟩ n hn
  refine ⟨d,hd,cd_add w (cd_trans w dn ⟨q,hq,nq⟩) dr pr,dn,?_⟩
  intro c k x y z hc hk km kn kd cx cy
  obtain ⟨u,_,kp⟩ := cd_mul w hk (count_mul w hn hq nq)
  obtain ⟨v,hv,kr⟩ := cd_mul w hk hr
  have cu := cd_trans w cy ⟨q,hq,am_compose w kn nq kp⟩
  exact gen c k y v z hc hk kn kr kd cy (cd_diff w hc hv cu cx (ag_distrib w pr kp kr km))

theorem count_greatest (w : rw_marked Q e o f M D P) (gcd : CountGCD Q e o a b d)
    (hc : rc_count Q e o c) (ca : CountDvd Q e o c a) (cb : CountDvd Q e o c b) :
    CountDvd Q e o c d :=
  gcd.2.2.2 c e a b d hc (count_one w) am_one_left am_one_left am_one_left ca cb

theorem count_euclid (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y z) (div : CountDvd Q e o p z) :
    CountDvd Q e o p x ∨ CountDvd Q e o p y := by
  obtain ⟨d,hd,⟨k,hk,dk⟩,dx,gen⟩ := count_gcd w hp.1 hx
  rcases hp.2.2.2 d k hd hk dk with de|ke
  · obtain ⟨t,_,py⟩ := cd_mul w hp.1 hy
    exact .inr (gen p y t z y hp.1 hy (aq_comm w py (cd_axis w hy))
      (aq_comm w xy (cd_axis w hy))
      (am_move w (am_one_right w (cd_axis w hy)) am_refl (am_rev de) am_refl)
      ⟨y,hy,py⟩ div)
  exact .inl (cd_move w dx (am_congr w (am_one_right w (cd_axis w hd)) dk am_refl (am_rev ke)) am_refl)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The division graph x = d q + r, with the strict bound witnessed by
    a nonzero count completing r to d. -/
def CountDivision (Q : X → X → Prop) (e o d x q r : X) : Prop :=
  rc_count Q e o q ∧ rc_count Q e o r ∧ Smaller Q e o r d ∧
    ∃ p, am_mul Q e o d q p ∧ IntrinsicSum Q p r x

theorem residue_exists (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q r, CountDivision Q e o d x q r := by
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb,nb⟩ := count_remainder w hx hd nd
  exact ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,p,dq,pr⟩

/-- If the second quotient is larger by at least one step, the first
    remainder already contains an entire modulus, contradicting its bound. -/
theorem residue_ordered (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (left : CountDivision Q e o d x q r) (right : CountDivision Q e o d x t s)
    (hk : rc_count Q e o k) (qk : IntrinsicSum Q q k t) :
    SameRow Q q t ∧ SameRow Q r s := by
  obtain ⟨_,_,⟨b,hb,nb,rb⟩,p,dq,pr⟩ := left
  obtain ⟨_,hs,_,n,dt,ns⟩ := right
  have g := an_group w
  rcases rc_cases hk with ko|⟨l,hl,lk⟩
  · have qt := (rc_add_zero w ko).mp qk
    have pn := am_congr w dq dt am_refl qt
    exact ⟨qt,g.cancel ((ag_rows w pn am_refl am_refl).mp pr) ns am_refl⟩
  have plus := g.reversible.toProbeSum.total
  have rd := ad_axis w dq
  obtain ⟨u,dl,_⟩ := am_total w rd l
  obtain ⟨v,dk,_⟩ := am_total w rd k
  have du := ag_distrib w (an_swap w lk) (am_one_right w rd) dl dk
  obtain ⟨a,vs⟩ := plus v s
  have ar := g.cancel (az_rotate w (ag_distrib w qk dq dk dt) vs ns) pr am_refl
  obtain ⟨m,us⟩ := plus u s
  have dm := az_rotate w du us ((ag_rows w am_refl am_refl ar).mp vs)
  obtain ⟨z,mb⟩ := plus m b
  have zo := g.cancel (az_rotate w dm mb rb)
    (g.reversible.toProbeSum.zero (ra_origin w) d).2 am_refl
  have hm := count_add w (count_mul w hd hl dl) hs us
  exact (nb (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl zo).mp mb)).2).elim

/-- Both outputs of division are unique as rows, including on carriers
    with more than one name for the same row. -/
theorem residue_unique (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (left : CountDivision Q e o d x q r) (right : CountDivision Q e o d x t s) :
    SameRow Q q t ∧ SameRow Q r s := by
  rcases rc_distance w left.1 right.1 with ⟨k,hk,qk|tk⟩
  · exact residue_ordered w hd left right hk qk
  obtain ⟨tq,sr⟩ := residue_ordered w hd right left hk tk
  exact ⟨am_rev tq,am_rev sr⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Division decides existence of a count quotient. -/
theorem cd_decide (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) :
    CountDvd Q e o d x ∨ ¬ CountDvd Q e o d x := by
  rcases hs_row_cases w x o with xo|nx
  · exact .inl (cd_zero w hd xo)
  rcases hs_row_cases w d o with do'|nd
  · right
    rintro ⟨_,_,dk⟩
    exact nx ((am_zero w dk).mpr (.inl do'))
  obtain ⟨q,r,qr⟩ := residue_exists w hx hd nd
  rcases hs_row_cases w r o with ro|nr
  · obtain ⟨hq,_,_,a,dq,ar⟩ := qr
    exact .inl ⟨q,hq,am_move w dq am_refl am_refl ((rc_add_zero w ro).mp ar)⟩
  right
  rintro ⟨t,ht,dt⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact nr (residue_unique w hd qr
    (show CountDivision Q e o d x t o from
      ⟨ht,rc_null am_refl,⟨d,hd,nd,(zero d).1⟩,x,dt,(zero x).2⟩)).2

/-- A test at each count either supplies the common goal G or certifies
    the local property R. Induction retains all previous certificates. -/
theorem cd_scan (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (G : Prop) (R : X → Prop)
    (move : ∀ x y, SameRow Q x y → R x → R y)
    (test : ∀ x, rc_count Q e o x → G ∨ R x) :
    G ∨ ∀ x, rc_count Q e o x → Within Q e o x n → R x := by
  refine rc_induct hn (fun a => G ∨ ∀ x, rc_count Q e o x → Within Q e o x a → R x) ?_ ?_
  · intro a ao
    have ha : rc_count Q e o a := rc_null ao
    rcases test a ha with done'|ok
    · exact .inl done'
    right
    rintro x hx ⟨v,hv,xv⟩
    have xo := (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl ao).mp xv)).1
    exact move a x (am_trans ao (am_rev xo)) ok
  intro a b ha ih ab
  rcases ih with done'|prev
  · exact .inl done'
  have hb := rc_succ ha ab
  rcases test b hb with done'|ok
  · exact .inl done'
  right
  rintro x hx ⟨v,hv,xv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · exact move b x (am_rev ((rc_add_zero w vo).mp xv)) ok
  obtain ⟨t,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  have ta := rc_injective w ((rc_add_step w cv xc).mp xv) ab am_refl
  exact prev x hx ⟨c,hc,(ag_rows w am_refl am_refl ta).mp xc⟩

theorem count_split (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (uz : ¬ SameRow Q z e) :
    CountPrime Q e o z ∨ ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
      am_mul Q e o x y z ∧ (¬ SameRow Q x e) ∧ ¬ SameRow Q y e := by
  let Split := ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
    am_mul Q e o x y z ∧ (¬ SameRow Q x e) ∧ ¬ SameRow Q y e
  let Pass (x : X) := ∀ y, rc_count Q e o y → am_mul Q e o x y z →
    SameRow Q x e ∨ SameRow Q y e
  have move : ∀ a b, SameRow Q a b → Pass a → Pass b := by
    intro a b ab test y hy by'
    rcases test y hy (am_move w by' (am_rev ab) am_refl am_refl) with ae|ye
    · exact .inl (am_trans (am_rev ab) ae)
    exact .inr ye
  have test : ∀ x, rc_count Q e o x → Split ∨ Pass x := by
    intro x hx
    rcases hs_row_cases w x e with xe|ux
    · exact .inr (fun _ _ _ => .inl xe)
    rcases cd_decide w hx hz with ⟨y,hy,xy⟩|no
    · rcases hs_row_cases w y e with ye|uy
      · have nx := fun r => nz ((am_zero w xy).mpr (.inl r))
        exact .inr (fun _ _ xt => .inr (am_trans ((am_cancel w nx xt xy).mpr am_refl) ye))
      exact .inl ⟨x,y,hx,hy,xy,ux,uy⟩
    exact .inr (fun y hy xy => (no ⟨y,hy,xy⟩).elim)
  rcases cd_scan w hz Split Pass move test with yes|none
  · exact .inr yes
  refine .inl ⟨hz,nz,uz,?_⟩
  intro x y hx hy xy
  rcases hs_row_cases w y e with ye|uy
  · exact .inr ye
  obtain ⟨v,hv,_,xv⟩ := cd_drop w hx hy nz xy uy
  exact none x hx ⟨v,hv,xv⟩ y hy xy

theorem count_prime_factor (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (nx : ¬ SameRow Q x o) (ux : ¬ SameRow Q x e) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x := by
  refine row_count_descent w (fun z => (¬ SameRow Q z o) → (¬ SameRow Q z e) →
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p z) ?_ hx nx ux
  intro z hz ih nz uz
  rcases count_split w hz nz uz with prime|⟨a,b,ha,hb,ab,ua,ub⟩
  · exact ⟨z,prime,cd_self w hz⟩
  obtain ⟨p,hp,pa⟩ := ih a ha (cd_drop w ha hb nz ab ub)
    (fun ao => nz ((am_zero w ab).mpr (.inl ao))) ua
  exact ⟨p,hp,cd_trans w pa ⟨b,hb,ab⟩⟩

theorem count_prime_induction (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (nx : ¬ SameRow Q x o) (S : X → Prop) (one : ∀ a, SameRow Q a e → S a)
    (step : ∀ p a b, CountPrime Q e o p → rc_count Q e o a → (¬ SameRow Q a o) →
      S a → am_mul Q e o p a b → S b) : S x := by
  refine row_count_descent w (fun z => (¬ SameRow Q z o) → S z) ?_ hx nx
  intro z hz ih nz
  rcases hs_row_cases w z e with ze|uz
  · exact one z ze
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hz nz uz
  have lt := cd_drop w ha hp.1 nz (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  have na := fun ao => nz ((am_zero w pa).mpr (.inr ao))
  exact step p a z hp ha na (ih a ha lt na) pa

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n : X}

/-- Starting at the unit, multiply by each successive count. Every nonzero
    count up to the current bound divides the resulting nonzero count. -/
theorem count_common_multiple (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d n → CountDvd Q e o d m := by
  refine rc_induct hn (fun a => ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
    ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a → CountDvd Q e o d m) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,am_one_live w,?_⟩
    rintro d hd nd ⟨v,hv,dv⟩
    have sum := (ag_rows w am_refl am_refl ao).mp dv
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv) sum).1).elim
  rintro a b ha ⟨m,hm,nm,prev⟩ ab
  have hb := rc_succ ha ab
  obtain ⟨t,ht,bm⟩ := cd_mul w hb hm
  refine ⟨t,ht,fun eq => ((am_zero w bm).mp eq).elim (roc_live w ha ab) nm,?_⟩
  rintro d hd nd ⟨v,hv,dv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · have db := (rc_add_zero w vo).mp dv
    exact ⟨m,hm,am_move w bm (am_rev db) am_refl am_refl⟩
  obtain ⟨y,dc⟩ := (an_group w).reversible.toProbeSum.total d c
  have ya := rc_injective w ((rc_add_step w cv dc).mp dv) ab am_refl
  have bound : Within Q e o d a := ⟨c,hc,(ag_rows w am_refl am_refl ya).mp dc⟩
  exact cd_trans w (prev d hd nd bound) ⟨b,hb,aq_comm w bm (cd_axis w hm)⟩

end

section
variable {X : Type} {Q M D P A B : X → X → Prop}
variable {e o f a b p x y z : X}

/-- Divisibility reverses inclusion of the sets of multiples. The
    generator b itself tests the implication from inclusion. -/
theorem count_image_order (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    CountDvd Q e o a b ↔ Inside (CountDvd Q e o b) (CountDvd Q e o a) :=
  ⟨fun ab {_} h => cd_trans w ab h,fun sub => sub (cd_self w hb)⟩

theorem count_image_inside (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (CountDvd Q e o a) (rc_count Q e o) := by
  rintro z ⟨x,hx,ax⟩
  exact count_mul w ha hx ax

theorem count_image_top (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    Inside (rc_count Q e o) (CountDvd Q e o a) ↔ SameRow Q a e := by
  constructor
  · intro full
    obtain ⟨x,hx,ax⟩ := full (count_one w)
    exact (factor_one w ha hx ax).1
  intro ae x hx
  exact ⟨x,hx,am_move w am_one_left (am_rev ae) am_refl am_refl⟩

/-- The image is proper. Every intermediate image of a count is
    either the given image or the entire counting set. -/
def CountCover (Q : X → X → Prop) (e o p : X) : Prop :=
  Inside (CountDvd Q e o p) (rc_count Q e o) ∧
  (¬ Inside (rc_count Q e o) (CountDvd Q e o p)) ∧
  ∀ a, rc_count Q e o a → Inside (CountDvd Q e o p) (CountDvd Q e o a) →
    Inside (CountDvd Q e o a) (CountDvd Q e o p) ∨ Inside (rc_count Q e o) (CountDvd Q e o a)

theorem count_image_prime (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    CountPrime Q e o p ↔ CountCover Q e o p := by
  constructor
  · intro prime
    refine ⟨count_image_inside w hp,fun full => prime.2.2.1 ((count_image_top w hp).mp full),?_⟩
    intro a ha sub
    obtain ⟨b,hb,ab⟩ := (count_image_order w hp).mpr sub
    rcases prime.2.2.2 a b ha hb ab with ae|be
    · exact .inr ((count_image_top w ha).mpr ae)
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
    exact .inl (fun {_} h => cd_move w h ap am_refl)
  rintro ⟨_,proper,gap⟩
  refine ⟨hp,np,fun pe => proper ((count_image_top w hp).mpr pe),?_⟩
  intro a b ha hb ab
  have div : CountDvd Q e o a p := ⟨b,hb,ab⟩
  rcases gap a ha ((count_image_order w hp).mp div) with sub|full
  · have ap := cd_antisymm w div ((count_image_order w ha).mpr sub)
    exact .inr ((am_cancel w np (am_move w ab ap am_refl am_refl)
      (am_one_right w (cd_axis w hp))).mpr am_refl)
  exact .inl ((count_image_top w ha).mp full)

/-- An image retains every name of every output row. -/
def RowMoved (Q : X → X → Prop) (S : X → Prop) (A : X → X → Prop) (z : X) : Prop :=
  ∃ y, Moved S A y ∧ SameRow Q y z

/-- Compare a candidate T with images of S under paired contact motions.
    Only the relation and the two predicates enter this test. -/
def ImmediateRowImage (Q : X → X → Prop) (S T : X → Prop) : Prop :=
  Inside T S ∧ (¬ Inside S T) ∧
  ∀ A B, pmv_pair Q A B → Inside (RowMoved Q S A) S → Inside T (RowMoved Q S A) →
    Inside (RowMoved Q S A) T ∨ Inside S (RowMoved Q S A)

theorem count_image_action (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) (z : X) :
    RowMoved Q (rc_count Q e o) A z ↔ CountDvd Q e o p z := by
  constructor
  · rintro ⟨y,⟨x,hx,xy⟩,yz⟩
    exact ⟨x,hx,am_move w (am_of (am_exact w pair) ep xy) am_refl am_refl yz⟩
  rintro ⟨x,hx,px⟩
  obtain ⟨y,xy⟩ := pair.1.1 x
  exact ⟨y,⟨x,hx,xy⟩,am_congr w (am_of (am_exact w pair) ep xy) px am_refl am_refl⟩

theorem count_action_cover (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) :
    CountCover Q e o p ↔ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  have toP := count_image_action w pair ep
  constructor
  · rintro ⟨sub,proper,gap⟩
    refine ⟨fun {z} h => sub ((toP z).mp h),
      fun full => proper (fun {z} h => (toP z).mp (full h)),?_⟩
    intro C E pc inside ac
    obtain ⟨a,ea⟩ := pc.1.1 e
    have ha : rc_count Q e o a := inside ⟨a,⟨e,count_one w,ea⟩,am_refl⟩
    have toA := count_image_action w pc ea
    rcases gap a ha (fun {z} h => (toA z).mp (ac ((toP z).mpr h))) with back|full
    · exact .inl (fun {z} h => (toP z).mpr (back ((toA z).mp h)))
    exact .inr (fun {z} h => (toA z).mpr (full h))
  rintro ⟨sub,proper,gap⟩
  refine ⟨fun {z} h => sub ((toP z).mpr h),
    fun full => proper (fun {z} h => (toP z).mpr (full h)),?_⟩
  intro a ha pa
  have hp : rc_count Q e o p := sub ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  obtain ⟨b,_,ab⟩ := pa (cd_self w hp)
  have na := fun ao => mark_live w pair ep ((am_zero w ab).mpr (.inl ao))
  obtain ⟨C,E,pair',ea⟩ := (ra_axis w (cd_axis w ha)).resolve_left na
  have pc := pmv_of pair'
  have toA := count_image_action w pc ea
  rcases gap C E pc (fun {z} h => count_image_inside w ha ((toA z).mp h))
      (fun {z} h => (toA z).mpr (pa ((toP z).mp h))) with back|full
  · exact .inl (fun {z} h => (toP z).mp (back ((toA z).mpr h)))
  exact .inr (fun {z} h => (toA z).mp (full h))

/-- A prime is exactly a possible destination of the unit under a
    motion giving an immediate proper image of the counting rows. -/
theorem count_prime_motion (w : rw_marked Q e o f M D P) :
    CountPrime Q e o p ↔ ∃ A B, pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  constructor
  · intro prime
    obtain ⟨A,B,pair,ep⟩ := (ra_axis w (cd_axis w prime.1)).resolve_left prime.2.1
    exact ⟨A,B,pmv_of pair,ep,(count_action_cover w (pmv_of pair) ep).mp
      ((count_image_prime w prime.1 prime.2.1).mp prime)⟩
  rintro ⟨A,B,pair,ep,test⟩
  have hp : rc_count Q e o p := test.1 ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  exact (count_image_prime w hp (mark_live w pair ep)).mpr ((count_action_cover w pair ep).mpr test)

end

#print axioms row_count_descent
#print axioms CountDvd
#print axioms CountPrime
#print axioms cd_axis
#print axioms cd_mul
#print axioms cd_zero
#print axioms cd_self
#print axioms cd_move
#print axioms cd_trans
#print axioms cd_add
#print axioms cd_diff
#print axioms cd_drop
#print axioms cd_antisymm
#print axioms CountGCD
#print axioms count_gcd
#print axioms count_greatest
#print axioms count_euclid
#print axioms CountDivision
#print axioms residue_exists
#print axioms residue_ordered
#print axioms residue_unique
#print axioms cd_decide
#print axioms cd_scan
#print axioms count_split
#print axioms count_prime_factor
#print axioms count_prime_induction
#print axioms count_common_multiple
#print axioms count_image_order
#print axioms count_image_inside
#print axioms count_image_top
#print axioms CountCover
#print axioms count_image_prime
#print axioms RowMoved
#print axioms ImmediateRowImage
#print axioms count_image_action
#print axioms count_action_cover
#print axioms count_prime_motion

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
