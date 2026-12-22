import Images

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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The division graph x = d q + r, with the strict bound witnessed by
    a nonzero count completing r to d. -/
def CountDivision (Q : X → X → Prop) (e o d x q r : X) : Prop :=
  rc_count Q e o q ∧ rc_count Q e o r ∧ Smaller Q e o r d ∧
    ∃ p, am_mul Q e o d q p ∧ IntrinsicSum Q p r x

/-- Congruence shares a remainder, with independent quotient witnesses. -/
def CongruentCount (Q : X → X → Prop) (e o d x y : X) : Prop :=
  ∃ q t r, CountDivision Q e o d x q r ∧ CountDivision Q e o d y t r

theorem residue_exists (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ q r, CountDivision Q e o d x q r := by
  obtain ⟨q,p,r,b,hq,dq,pr,hr,hb,rb,nb⟩ := count_remainder w hx hd nd
  exact ⟨q,r,hq,hr,⟨b,hb,nb,rb⟩,p,dq,pr⟩

theorem residue_count (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (h : CountDivision Q e o d x q r) : rc_count Q e o x := by
  obtain ⟨hq,hr,_,p,dq,pr⟩ := h
  exact count_add w (count_mul w hd hq dq) hr pr

theorem residue_counts (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (h : CongruentCount Q e o d x y) : rc_count Q e o x ∧ rc_count Q e o y := by
  obtain ⟨_,_,_,hx,hy⟩ := h
  exact ⟨residue_count w hd hx,residue_count w hd hy⟩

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

theorem residue_move (w : rw_marked Q e o f M D P)
    (h : CountDivision Q e o d x q r) (rs : SameRow Q r s) :
    CountDivision Q e o d x q s := by
  obtain ⟨hq,hr,⟨b,hb,nb,rb⟩,p,dq,pr⟩ := h
  exact ⟨hq,count_move w hr rs,⟨b,hb,nb,(ag_rows w rs am_refl am_refl).mp rb⟩,
    p,dq,(ag_rows w am_refl rs am_refl).mp pr⟩

theorem residue_refl (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) : CongruentCount Q e o d x x := by
  obtain ⟨q,r,h⟩ := residue_exists w hx hd nd
  exact ⟨q,q,r,h,h⟩

theorem residue_symm (h : CongruentCount Q e o d x y) : CongruentCount Q e o d y x := by
  obtain ⟨q,t,r,a,b⟩ := h
  exact ⟨t,q,r,b,a⟩

theorem residue_trans (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (xy : CongruentCount Q e o d x y) (yz : CongruentCount Q e o d y z) :
    CongruentCount Q e o d x z := by
  obtain ⟨q,t,r,hx,hy⟩ := xy
  obtain ⟨u,v,s,hy',hz⟩ := yz
  exact ⟨q,v,s,residue_move w hx (residue_unique w hd hy hy').2,hz⟩

/-- Adding d k shifts the quotient by k and keeps the same remainder. -/
theorem residue_add_multiple (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k p) (xp : IntrinsicSum Q x p y) :
    CongruentCount Q e o d x y := by
  obtain ⟨q,r,h⟩ := residue_exists w hx hd nd
  obtain ⟨u,dq,ur⟩ := h.2.2.2
  obtain ⟨t,qk⟩ := (an_group w).reversible.toProbeSum.total q k
  obtain ⟨v,dt,_⟩ := am_total w (ad_axis w dk) t
  have rv := az_rotate w (an_swap w ur) (ag_distrib w qk dq dk dt) xp
  exact ⟨q,t,r,h,count_add w h.1 hk qk,h.2.1,h.2.2.1,v,dt,an_swap w rv⟩

theorem residue_add_right (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (hz : rc_count Q e o z) (xz : IntrinsicSum Q x z a) (yz : IntrinsicSum Q y z b) :
    CongruentCount Q e o d a b := by
  obtain ⟨q,t,r,⟨hq,hr,_,p,dq,pr⟩,ht,_,_,n,dt,nr⟩ := xy
  obtain ⟨v,rz⟩ := (an_group w).reversible.toProbeSum.total r z
  have hv := count_add w hr hz rz
  have va := residue_add_multiple w hv hd nd hq dq (an_swap w (az_rotate w pr rz xz))
  have vb := residue_add_multiple w hv hd nd ht dt (an_swap w (az_rotate w nr rz yz))
  exact residue_trans w hd (residue_symm va) vb

theorem residue_add (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (uv : CongruentCount Q e o d u v) (xu : IntrinsicSum Q x u a) (yv : IntrinsicSum Q y v b) :
    CongruentCount Q e o d a b := by
  obtain ⟨z,yu⟩ := (an_group w).reversible.toProbeSum.total y u
  exact residue_trans w hd (residue_add_right w hd nd xy (residue_counts w hd uv).1 xu yu)
    (residue_add_right w hd nd uv (residue_counts w hd xy).2 (an_swap w yu) (an_swap w yv))

theorem residue_mul_right (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (hz : rc_count Q e o z) (xz : am_mul Q e o x z a) (yz : am_mul Q e o y z b) :
    CongruentCount Q e o d a b := by
  obtain ⟨q,t,r,⟨hq,hr,_,p,dq,pr⟩,ht,_,_,n,dt,nr⟩ := xy
  obtain ⟨v,rz,_⟩ := am_total w (am_star_axis w (rc_self w hr)) z
  have hv := count_mul w hr hz rz
  obtain ⟨i,qz,_⟩ := am_total w (am_star_axis w (rc_self w hq)) z
  obtain ⟨j,tz,_⟩ := am_total w (am_star_axis w (rc_self w ht)) z
  obtain ⟨k,di,_⟩ := am_total w (ad_axis w dq) i
  obtain ⟨l,dj,_⟩ := am_total w (ad_axis w dt) j
  have kv := ad_right w (an_group w) pr (am_compose w dq qz di) rz xz
  have lv := ad_right w (an_group w) nr (am_compose w dt tz dj) rz yz
  exact residue_trans w hd
    (residue_symm (residue_add_multiple w hv hd nd (count_mul w hq hz qz) di (an_swap w kv)))
    (residue_add_multiple w hv hd nd (count_mul w ht hz tz) dj (an_swap w lv))

theorem residue_mul (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (xy : CongruentCount Q e o d x y)
    (uv : CongruentCount Q e o d u v) (xu : am_mul Q e o x u a) (yv : am_mul Q e o y v b) :
    CongruentCount Q e o d a b := by
  obtain ⟨cu,cv⟩ := residue_counts w hd uv
  obtain ⟨z,yu,_⟩ := am_total w (ad_axis w yv) u
  exact residue_trans w hd (residue_mul_right w hd nd xy cu xu yu)
    (residue_mul_right w hd nd uv (residue_counts w hd xy).2
      (aq_comm w yu (am_star_axis w (rc_self w cu)))
      (aq_comm w yv (am_star_axis w (rc_self w cv))))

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

#print axioms CountDivision
#print axioms CongruentCount
#print axioms residue_exists
#print axioms residue_count
#print axioms residue_counts
#print axioms residue_ordered
#print axioms residue_unique
#print axioms residue_move
#print axioms residue_refl
#print axioms residue_symm
#print axioms residue_trans
#print axioms residue_add_multiple
#print axioms residue_add_right
#print axioms residue_add
#print axioms residue_mul_right
#print axioms residue_mul
#print axioms cd_decide
#print axioms cd_scan
#print axioms count_split
#print axioms count_prime_factor
#print axioms count_prime_induction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
