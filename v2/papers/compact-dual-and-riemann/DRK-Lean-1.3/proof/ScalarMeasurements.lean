import ScalarOperations

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## RowAreaLinear -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p s n : X}

theorem raq_linear (w : rw_marked Q e o f M D P)
    (m : rmv Q e o x y v u) (av : am_mul Q e o a v t) (au : am_mul Q e o a u z) :
    rmv Q e o x y t z := by
  obtain ⟨b,c,h,bx,s⟩ := m
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w av) b
  obtain ⟨j,ac,_⟩ := am_total w (ad_axis w av) c
  exact ⟨i,j,ap_linear w h av ab,am_compose w ab bx ac,ag_distrib w s av ac au⟩

theorem raq_add_map (w : rw_marked Q e o f M D P)
    (m : rmv Q e o x y v u) (n : rmv Q e o x y k t)
    (vk : IntrinsicSum Q v k a) (ut : IntrinsicSum Q u t b) : rmv Q e o x y a b := by
  obtain ⟨i,j,vy,ix,vj⟩ := m
  obtain ⟨l,p,ky,lx,kp⟩ := n
  obtain ⟨c,rc,il,_⟩ := ah_sum w vy.1 ky.1
  obtain ⟨d,cx,_⟩ := am_total w rc x
  exact ⟨c,d,ap_add w vy ky vk il,cx,
    raq_medial w vj kp vk (ad_right w (an_group w) il ix lx cx) ut⟩

end

/-! ## RowAreaEffect -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p q r s n g : X}

/-- Change of oriented area on one ordered pair. -/
def raq_effect (Q : X → X → Prop) (e f o x y q i j : X) :=
  ∀ {u v a b}, rmv Q e o x y i u → rmv Q e o x y j v → wa Q e f o i j a →
    am_mul Q e o q a b → wa Q e f o u v b

theorem raq_flip (w : rw_marked Q e o f M D P)
    (g : raq_effect Q e f o x y q i j) : raq_effect Q e f o x y q j i := by
  intro v u a b mv mu h t
  obtain ⟨c,ac,_⟩ := (an_group w).inverse a
  obtain ⟨d,cd,_⟩ := am_total w (ad_axis w t) c
  exact wa_flip w (g mu mv (wa_flip w h ac) cd)
    (an_swap w (ag_distrib w ac t cd (am_zero_right w (ad_axis w t))))

theorem raq_grow (w : rw_marked Q e o f M D P)
    (m : am_mul Q e o c i j) (g : raq_effect Q e f o x y q i k) :
    raq_effect Q e f o x y q j k := by
  intro v t a b mv mt h ab
  obtain ⟨u,mu⟩ := rmv_total w x y i
  obtain ⟨s,cu,_⟩ := am_total w (ad_axis w m) u
  have cv := am_move w cu am_refl am_refl (rmv_unique w (raq_linear w mu m cu) mv)
  obtain ⟨d,hd⟩ := wa_total w i k
  obtain ⟨l,dl,_⟩ := am_total w (ad_axis w m) d
  have da := am_move w dl am_refl am_refl (wa_unique w (wa_scale w hd m dl) h)
  obtain ⟨p,dp,_⟩ := am_total w (ad_axis w ab) d
  exact wa_scale w (g mu mt hd dp) cv (raq_cross w dp da ab)

theorem raq_join (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q i j l)
    (g : raq_effect Q e f o x y q i k) (r : raq_effect Q e f o x y q j k) :
    raq_effect Q e f o x y q l k := by
  intro z t a b mz mt h ab
  obtain ⟨u,mu⟩ := rmv_total w x y i
  obtain ⟨v,mv⟩ := rmv_total w x y j
  have law := (an_group w).reversible
  obtain ⟨m,uv⟩ := law.total u v
  have uz := (ag_rows w am_refl am_refl (rmv_unique w (raq_add_map w mu mv s uv) mz)).mp uv
  obtain ⟨c,hc⟩ := wa_total w i k
  obtain ⟨d,hd⟩ := wa_total w j k
  obtain ⟨n,cd⟩ := law.total c d
  have ca := (ag_rows w am_refl am_refl (wa_unique w (wa_add w hc hd s cd) h)).mp cd
  obtain ⟨p,cp,_⟩ := am_total w (ad_axis w ab) c
  obtain ⟨r',dr,_⟩ := am_total w (ad_axis w ab) d
  exact wa_add w (g mu mt hc cp) (r mv mt hd dr) uz (ag_distrib w ca cp dr ab)

theorem raq_diagonal (w : rw_marked Q e o f M D P) :
    raq_effect Q e f o x y q i i := by
  intro u v a b mu mv h ab
  have bo := (am_zero w ab).mpr (.inr (wa_unique w h (wa_self w i)))
  exact wa_compat w (wa_self w u) am_refl (rmv_unique w mu mv) (am_rev bo)

/-- The frame computation extends to all probes, including at singular pairs. -/
theorem raq_factor (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) (i j : X) :
    raq_effect Q e f o x y q i j := by
  have ef : raq_effect Q e f o x y q e f := by
    intro u v b c mu mv hb bc
    have cq := am_congr w bc (am_one_right w (ad_axis w bc)) (am_refl)
      (wa_unique w hb (wa_unit w))
    exact wa_compat w (raq_basis w mu mv h s) am_refl am_refl (am_rev cq)
  have extend {k : X} (a : raq_effect Q e f o x y q e k)
      (b : raq_effect Q e f o x y q f k) (l : X) : raq_effect Q e f o x y q l k :=
    raq_span w (fun r => raq_effect Q e f o x y q r k) a b
      (fun m p => raq_grow w m p) (fun m p r => raq_join w m p r) l
  intro u v c d hu hv hc m
  exact extend (raq_flip w (extend (raq_diagonal w) (raq_flip w ef) j))
    (raq_flip w (extend ef (raq_diagonal w) j)) i hu hv hc m

end

/-! ## RowAreaRead -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A P : X → X → Prop}
variable {p q r s n g : X}
variable {R₀ : X → X → X → X → Prop}

def raq_bridge (Q : X → X → Prop) (e f o : X) :=
  ∀ {x y u v a}, wa Q e f o u v a → (ev_link Q x y u v ↔ wa Q e f o x y a)

theorem raq_separate (w : rw_marked Q e o f M D P)
    (all : ∀ k a, wa Q e f o x k a → wa Q e f o y k a) : SameRow Q x y := by
  obtain ⟨a,h⟩ := wa_total w x f
  obtain ⟨b,g⟩ := wa_total w x e
  obtain ⟨c,bc,_⟩ := (an_group w).inverse b
  exact raq_coords w (wa_read w h) (wa_other w (wa_flip w g bc))
    (wa_read w (all f a h)) (wa_other w (wa_flip w (all e b g) bc))

/-- The stationary readout of a simultaneous change is multiplication
    by its area factor, including when this factor vanishes. -/
theorem raq_stationary (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (rq : Aligned Q e q) (total : ∀ p, ∃ u, A p u)
    (effect : ∀ {i j u v a b}, A i u → A j v → wa Q e f o i j a →
      am_mul Q e o q a b → wa Q e f o u v b) :
    rf_reproduce Q A x z ↔ am_mul Q e o q x z := by
  constructor
  · intro test
    obtain ⟨t,xt,_⟩ := am_total w rq x
    apply am_move w xt am_refl am_refl
    apply raq_separate w
    intro k b tb
    obtain ⟨u,xu⟩ := total x
    obtain ⟨v,kv⟩ := total k
    obtain ⟨a,h⟩ := wa_total w x k
    obtain ⟨d,ad,_⟩ := am_total w rq a
    have db := wa_unique w (wa_scale w h xt ad) tb
    exact (link (effect xu kv h (am_move w ad am_refl am_refl db))).mp (test xu kv)
  intro xz k u v xu kv
  obtain ⟨a,h⟩ := wa_total w x k
  obtain ⟨b,ab,_⟩ := am_total w rq a
  exact (link (effect xu kv h ab)).mpr (wa_scale w h xz ab)

theorem raq_first (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (h : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) :
    rf_reproduce Q (R₀ x y) v z ↔ am_mul Q e o q v z :=
  raq_stationary w link (an_sum_axis w am_unit h.1 s) (r.1 x y)
    (fun m n t p => raq_factor w h s _ _ (r.2 m) (r.2 n) t p)

theorem raq_total (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (x y v : X) : ∃ z, rf_action Q R₀ x y v z := by
  obtain ⟨u,vu⟩ := r.1 x y v
  obtain ⟨a,h,_⟩ := ap_total w x y
  obtain ⟨q,rq,s,_⟩ := ah_sum w am_unit h.1
  obtain ⟨z,uz,_⟩ := am_total w rq u
  exact ⟨z,u,vu,(raq_first w link r h s).mpr uz⟩

/-- For the second observation, each displaced vector is read at its
    own output. Both columns carry the first scaling, in addition to
    the change of area of the original map. -/
theorem raq_second (w : rw_marked Q e o f M D P) (link : raq_bridge Q e f o)
    (r : raq_move Q e o R₀) (p : ac_compact Q e o x y c) :
    rf_reproduce Q (rf_action Q R₀ x y) v z ↔ am_mul Q e o c v z := by
  obtain ⟨a,h,q,d,s,qq,qd⟩ := p
  have rq := ad_axis w qq
  refine raq_stationary w link (am_closed w qd (am_closed w qq rq)) (raq_total w link r x y) ?_
  rintro i j u t b l ⟨g,ig,gu⟩ ⟨m,jm,mt⟩ ij bl
  obtain ⟨k,bk,_⟩ := am_total w rq b
  obtain ⟨n,kn,_⟩ := am_total w rq k
  obtain ⟨p,np,_⟩ := am_total w rq n
  have gm := raq_factor w h s i j (r.2 ig) (r.2 jm) ij bk
  have um := wa_scale w gm ((raq_first w link r h s).mp gu) kn
  have ut := raq_scale_two w um ((raq_first w link r h s).mp mt) np
  exact wa_compat w ut am_refl am_refl (am_congr w
    (am_compose w qd (am_compose w qq bk kn) np) bl am_refl am_refl)

end

/-! ## RowShearStep -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k l x y w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A P : X → X → Prop}

/-- Replace the first vector by itself plus a multiple of the second. -/
def rsh_step (Q : X → X → Prop) (e o x y u : X) :=
  ∃ a b, am_mul Q e o a y b ∧ IntrinsicSum Q x b u

/-- The allowed tests survive shears in either argument and take
    a single truth value on all diagonal pairs. -/
def rsh_test (Q : X → X → Prop) (e o : X) (A : X → X → Prop) :=
  (∀ x y u, rsh_step Q e o x y u → A x y → A u y) ∧
  (∀ x y v, rsh_step Q e o y x v → A x y → A x v) ∧
  ∀ x y, A x x → A y y

theorem rsh_invariant (w : rw_marked Q e o f M D P) (a : X) :
    rsh_test Q e o (fun x y => wa Q e f o x y a) := by
  have r := (an_group w).reversible
  refine ⟨?_,?_,?_⟩
  · rintro x y u ⟨b,c,by',s⟩ h
    exact wa_add w h (wa_scale w (wa_self w y) by' (am_zero_right w (ad_axis w by')))
      s (r.zero (ra_origin w) a).2
  · rintro x y v ⟨b,c,bx,s⟩ h
    exact raq_add_two w h (raq_scale_two w (wa_self w x) bx (am_zero_right w (ad_axis w bx)))
      s (r.zero (ra_origin w) a).2
  · intro x y h
    exact wa_compat w (wa_self w y) am_refl am_refl (wa_unique w (wa_self w x) h)

/-- The negative coefficient reverses the step on the original names. -/
theorem rsh_reverse (w : rw_marked Q e o f M D P)
    (s : rsh_step Q e o x y u) : rsh_step Q e o u y x := by
  obtain ⟨a,b,ay,xb⟩ := s
  have g := an_group w
  obtain ⟨c,ac,_⟩ := g.inverse a
  obtain ⟨d,cy,_⟩ := am_total w (az_diff_axis w (ad_axis w ay) (am_null w) ac) y
  have bd := ad_right w g ac ay cy am_zero_left
  exact ⟨c,d,cy,an_swap w (az_rotate w (an_swap w bd) (an_swap w xb)
    (g.reversible.zero g.origin x).1)⟩

theorem rsh_one (w : rw_marked Q e o f M D P) (t : rsh_test Q e o A)
    (s : rsh_step Q e o x y u) : A x y ↔ A u y :=
  ⟨t.1 x y u s,t.1 u y x (rsh_reverse w s)⟩

theorem rsh_two (w : rw_marked Q e o f M D P) (t : rsh_test Q e o A)
    (s : rsh_step Q e o y x v) : A x y ↔ A x v :=
  ⟨t.2.1 x y v s,t.2.1 x v y (rsh_reverse w s)⟩

/-- Coefficient zero allows any representative of the unchanged row. -/
theorem rsh_alias (w : rw_marked Q e o f M D P) (y : X) (r : SameRow Q x u) :
    rsh_step Q e o x y u :=
  ⟨o,o,am_zero_left,(ag_rows w am_refl am_refl r).mp
    ((an_group w).reversible.zero (ra_origin w) x).2⟩

theorem rsh_from_zero (w : rw_marked Q e o f M D P) (h : SameRow Q x o) (y : X) :
    rsh_step Q e o x y y :=
  ⟨e,y,am_one_left,(ag_rows w h am_refl am_refl).mpr
    ((an_group w).reversible.zero (ra_origin w) y).1⟩

/-- A nonzero reading of the second vector lets a shear assign
    any prescribed value to that reading of the first. -/
theorem rsh_set (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o y k b) (nz : ¬ SameRow Q b o) (x : X) (rc : Aligned Q e c) :
    ∃ u, rsh_step Q e o x y u ∧ ap_value Q e o u k c := by
  obtain ⟨a,xa,_⟩ := ap_total w x k
  obtain ⟨d,rd,da,_⟩ := ah_subtract w rc xa.1
  obtain ⟨j,jb⟩ := ap_divide w p.1 rd nz
  obtain ⟨l,jy,_⟩ := am_total w (ad_axis w jb) y
  obtain ⟨u,xl⟩ := (an_group w).reversible.total x l
  exact ⟨u,⟨j,l,jy,xl⟩,ap_add w xa (ap_linear w p jy jb) xl (an_swap w da)⟩

/-- A zero second coordinate puts the vector on the scalar axis. -/
theorem rsh_flat (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x f o) : Aligned Q e x := by
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨ae,af⟩ := ap_coordinates w ((an_group w).reversible.zero (ra_origin w) a).2
    (am_zero_left (x := f)) xa.1
  exact am_along xa.1 (raq_coords w ae af xa h)

/-- A unit second coordinate writes the second vector as the marked
    direction plus a scalar. -/
theorem rsh_split (w : rw_marked Q e o f M D P) (h : ap_value Q e o y f e) :
    ∃ c, Aligned Q e c ∧ IntrinsicSum Q f c y := by
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨u,cf⟩ := (an_group w).reversible.total c f
  obtain ⟨ue,uf⟩ := ap_coordinates w cf am_one_left yc.1
  exact ⟨c,yc.1,(ag_rows w am_refl am_refl (raq_coords w ue uf yc h)).mp (an_swap w cf)⟩

end

/-! ## RowShear -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A P : X → X → Prop}

/-- A pivot that is zero on the first axis reduces both sides
    to diagonal pairs. This is the singular case of elimination. -/
theorem rsh_singular (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (s : rsh_step Q e o x y y ∨ rsh_step Q e o y x x) : A x y ↔ A a f := by
  have r := rsh_invariant w a
  have d : (A x y ↔ A f f) ∧ SameRow Q a o := by
    rcases s with l|l
    · exact ⟨(rsh_one w t l).trans ⟨t.2.2 y f,t.2.2 f y⟩,
        wa_unique w (r.1 x y y l h) (wa_self w y)⟩
    · exact ⟨(rsh_two w t l).trans ⟨t.2.2 x f,t.2.2 f x⟩,
        wa_unique w (r.2.1 x y x l h) (wa_self w x)⟩
  exact d.1.trans (rsh_one w t (rsh_from_zero w d.2 f)).symm

/-- With no pivot in the second coordinate both vectors are scalar.
    If the first is nonzero, one shear makes the second equal to it. -/
theorem rsh_both_flat (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f o) (hy : ap_value Q e o y f o) : A x y ↔ A a f := by
  apply rsh_singular w h t
  rcases ag_classify w x with z|⟨k,xk⟩
  · exact .inl (rsh_from_zero w ((am_is_zero w).mp z) y)
  have rx := rsh_flat w hx
  obtain ⟨d,rd,dy,_⟩ := ah_subtract w rx (rsh_flat w hy)
  obtain ⟨j,jx⟩ := ap_divide w rx rd (fun r => (am_is_zero w).mpr r k xk)
  exact .inr ⟨j,d,jx,an_swap w dy⟩

/-- The second coordinates have become zero and one. A nonzero first
    vector can now remove the scalar part of the second vector. -/
theorem rsh_lower (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f o) (hy : ap_value Q e o y f e) : A x y ↔ A a f := by
  rcases ag_classify w x with z|⟨k,xk⟩
  · exact rsh_singular w h t (.inl (rsh_from_zero w ((am_is_zero w).mp z) y))
  have rx := rsh_flat w hx
  obtain ⟨c,rc,fc⟩ := rsh_split w hy
  obtain ⟨j,jx⟩ := ap_divide w rx rc (fun r => (am_is_zero w).mpr r k xk)
  have s : rsh_step Q e o f x y := ⟨j,c,jx,fc⟩
  have xf := (rsh_two w (rsh_invariant w a) s).mpr h
  have xa := ap_unique w (ap_scalar w rx) (wa_read w xf)
  exact (rsh_two w t s).symm.trans (rsh_one w t (rsh_alias w f xa))

theorem rsh_unit_pivot (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hy : ap_value Q e o y f e) : A x y ↔ A a f := by
  obtain ⟨u,s,uf⟩ := rsh_set w hy (am_one_live w) x (am_null w)
  exact (rsh_one w t s).trans (rsh_lower w ((rsh_invariant w a).1 x y u s h) t uf hy)

theorem rsh_pivot (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A)
    (hx : ap_value Q e o x f b) (nz : ¬ SameRow Q b o) : A x y ↔ A a f := by
  obtain ⟨v,s,vf⟩ := rsh_set w hx nz y am_unit
  exact (rsh_two w t s).trans (rsh_unit_pivot w ((rsh_invariant w a).2.1 x y v s h) t vf)

/-- Every allowed test at a pair has exactly its truth value
    at the pair consisting of the oriented area and the second mark. -/
theorem rsh_normal (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (t : rsh_test Q e o A) : A x y ↔ A a f := by
  obtain ⟨b,xb,_⟩ := ap_total w x f
  rcases ag_classify w b with z|⟨k,bk⟩
  · have hx := ap_compat w xb am_refl am_refl ((am_is_zero w).mp z)
    obtain ⟨c,yc,_⟩ := ap_total w y f
    rcases ag_classify w c with l|⟨k,ck⟩
    · exact rsh_both_flat w h t hx (ap_compat w yc am_refl am_refl ((am_is_zero w).mp l))
    obtain ⟨u,s,uf⟩ := rsh_set w yc (fun r => (am_is_zero w).mpr r k ck) x am_unit
    exact (rsh_one w t s).trans (rsh_pivot w ((rsh_invariant w a).1 x y u s h) t uf (am_one_live w))
  exact rsh_pivot w h t xb (fun r => (am_is_zero w).mpr r k bk)

/-- Equal oriented areas suffice for indistinguishability by every
    shear test, including for dependent pairs. -/
theorem rsh_complete (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (g : wa Q e f o u v a)
    (t : rsh_test Q e o A) (p : A x y) : A u v :=
  (rsh_normal w g t).mpr ((rsh_normal w h t).mp p)

end

/-! ## RowAreaBridge -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A P : X → X → Prop}
variable {p q r s g : X}
variable {R₀ : X → X → X → X → Prop}

/-- Every legal comparison is invariant under shears, and the converse
    uses the same stationary contact tests on the original names. -/
theorem raq_tests (w : rw_marked Q e o f M D P) :
    ev_test Q A ↔ rsh_test Q e o A := by
  constructor
  · intro h
    exact ⟨fun x y z s => h.1 x y z ((rsp_iff w).mpr s),
      fun x y z s => h.2.1 x y z ((rsp_iff w).mpr s),h.2.2⟩
  intro h
  exact ⟨fun x y z s => h.1 x y z ((rsp_iff w).mp s),
    fun x y z s => h.2.1 x y z ((rsp_iff w).mp s),h.2.2⟩

theorem raq_link (w : rw_marked Q e o f M D P) : raq_bridge Q e f o := by
  intro x y u v a h
  constructor
  · intro r
    obtain ⟨b,g⟩ := wa_total w x y
    have ub := r _ ((raq_tests w).mpr (rsh_invariant w b)) g
    exact wa_compat w g am_refl am_refl (wa_unique w ub h)
  intro g A test t
  exact rsh_complete w g h ((raq_tests w).mp test) t

theorem raq_compact (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_value Q R₀ e x y z ↔ ac_compact Q e o x y z := by
  obtain ⟨a,p,_⟩ := (ac_total w x y).1
  have h : Aligned Q e a := by
    obtain ⟨b,_,q,d,_,qq,qd⟩ := p
    exact am_closed w qd (am_closed w qq (ad_axis w qq))
  constructor
  · intro rz
    have az := (raq_second w (raq_link w) r p).mp rz
    exact (ac_move w am_refl am_refl (am_congr w (am_one_right w h) az am_refl am_refl)).1 p
  intro g
  exact (raq_second w (raq_link w) r p).mpr
    (am_move w (am_one_right w h) am_refl am_refl (ac_compact_unique w p g))

theorem raq_inverse (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (p : ac_compact Q e o x y a) :
    rf_inverse Q (rf_action Q R₀ x y) e z ↔ ac_recip Q e o a z := by
  have read : ∀ i j, rf_reproduce Q (rf_action Q R₀ x y) i j ↔ am_mul Q e o a i j :=
    fun _ _ => raq_second w (raq_link w) r p
  constructor
  · rintro (⟨zo,h⟩|h)
    · have az := (read _ _).mp h
      have eq := am_congr w (am_one_right w (ad_axis w az)) az am_refl am_refl
      exact .inl ⟨am_trans eq ((am_is_zero w).mp zo),(am_is_zero w).mp zo⟩
    exact .inr ((read _ _).mp h)
  rintro (⟨ao,zo⟩|h)
  · exact .inl ⟨(am_is_zero w).mpr zo,(read _ _).mpr (.inl ⟨ao,zo⟩)⟩
  exact .inr ((read _ _).mpr h)

theorem raq_partner (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_partner Q R₀ e x y z ↔ ac_partner Q e o x y z := by
  constructor
  · rintro ⟨t,c,i⟩
    obtain ⟨a,p,_⟩ := (ac_total w t y).1
    exact (ac_dual_iff w ((raq_cycle w r).mp c) p).mpr ((raq_inverse w r p).mp i)
  intro h
  obtain ⟨t,s,_⟩ := (an_group w).inverse x
  obtain ⟨a,p,_⟩ := (ac_total w t y).1
  exact ⟨t,(raq_cycle w r).mpr s,(raq_inverse w r p).mpr (ac_duality w s p h)⟩

end

/-! ## RowAreaObserve -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b h k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {L : X → X → X → Prop}
variable {r s : X}
variable {R₀ : X → X → X → X → Prop}

/-- The input of this test is just the relation and the unit mark.
    Neither a second axis nor a choice of blank representative occurs. -/
def rax_admits (Q : X → X → Prop) (e : X) (R₀ : X → X → X → X → Prop) :=
  ∀ o, Origin Q o → rax_rule Q e o R₀

/-- Both tables are read through contacts alone, using the same change.
    No scalar operations, determinant or exponent enter the test. -/
def rax_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ R₀, rax_admits Q e R₀ ∧
    (∀ x y z, K x y z ↔ rf_value Q R₀ e x y z) ∧
    (∀ x y z, L x y z ↔ rf_partner Q R₀ e x y z)

theorem rax_admission (w : rw_marked Q e o f M D P) :
    rax_admits Q e R₀ ↔ raq_move Q e o R₀ := by
  refine ⟨fun h => rax_force w (h o (ra_origin w)),?_⟩
  intro r u ou
  obtain ⟨⟨t,proj,_,swap⟩,cycle⟩ := rax_rule_of_move w r
  refine ⟨⟨t,proj,?_,swap⟩,cycle⟩
  intro y v z h
  obtain ⟨a,b,_,m,s⟩ := r.2 h
  have bo := (am_zero w m).mpr (.inr ((am_is_zero w).mp ou))
  exact (an_group w).single s ((an_group w).reversible.zero ((am_is_zero w).mpr bo) v).2

theorem rax_formula (w : rw_marked Q e o f M D P) :
    rax_observe Q e K L ↔
      (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  constructor
  · rintro ⟨_,rule,k,l⟩
    have r := (rax_admission w).mp rule
    exact ⟨fun x y z => (k x y z).trans (raq_compact w r),
      fun x y z => (l x y z).trans (raq_partner w r)⟩
  rintro ⟨k,l⟩
  have r := raq_canonical w
  exact ⟨_,(rax_admission w).mpr r,fun x y z => (k x y z).trans (raq_compact w r).symm,
    fun x y z => (l x y z).trans (raq_partner w r).symm⟩

end

/-! ## RowAreaLiteral -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B P T U : X → X → Prop}
variable {L : X → X → X → Prop}
variable {p q r n g : X}

theorem rax_literal (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.observe Q e K L ↔ rax_observe Q e K L := by
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  let quiet (k y : X) := ∀ t, along k t → ¬ Q y t
  let step (x y u : X) := ∀ k, quiet k y → same k x u
  let test (B : X → X → Prop) :=
    (∀ x y u, step x y u → B x y → B u y) ∧
    (∀ x y v, step y x v → B x y → B x v) ∧
    ∀ x y, B x x → B y y
  let link (x y u v : X) := ∀ B, test B → B x y → B u v
  let read (T : X → X → Prop) (x z : X) :=
    ∀ k u v, T x u → T k v → link z k u v
  let cycle (Z : X → X → X → X → Prop) (x t : X) :=
    ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i
  let action (Z : X → X → X → X → Prop) (x y v z : X) :=
    ∃ u, Z x y v u ∧ read (Z x y) u z
  let inverse (T : X → X → Prop) (z : X) :=
    (blank z ∧ read T e z) ∨ read T z e
  let allowed (Z : X → X → X → X → Prop) :=
    ∀ o, blank o →
    ((∀ x y v, ∃ u, Z x y v u) ∧
     (∀ k x a y v u b, ¬ blank k → Z x y v u → Z a y v b →
       same k x a → same k u b) ∧
     (∀ y v u, Z o y v u → row u v) ∧
     (∀ x y v k u t, Z x y v u → Z y x k t → (Q u k ↔ Q v t))) ∧
     ∀ n z, cycle Z e n → Z n e e z → blank z

  have same_iff (k x y : X) : same k x y ↔ Same Q k x y := rw_same w.1
  have quiet_iff (k x : X) : quiet k x ↔ sx_quiet Q k x := by
    constructor
    · exact fun p z g => p z (rw_line.mpr (rw_align g))
    intro p z hz xz
    obtain ⟨u,hu,xu⟩ := rw_hit w.1 hz xz
    exact p u hu xu
  have step_iff (x y u : X) : step x y u ↔ ev_step Q x y u :=
    ⟨fun p k q => (same_iff _ _ _).mp (p k ((quiet_iff _ _).mpr q)),
     fun p k q => (same_iff _ _ _).mpr (p k ((quiet_iff _ _).mp q))⟩
  have test_iff (B : X → X → Prop) : test B ↔ ev_test Q B := by
    constructor
    · intro p
      exact ⟨fun i j k h => p.1 i j k ((step_iff _ _ _).mpr h),
        fun i j k h => p.2.1 i j k ((step_iff _ _ _).mpr h),p.2.2⟩
    intro p
    exact ⟨fun i j k h => p.1 i j k ((step_iff _ _ _).mp h),
      fun i j k h => p.2.1 i j k ((step_iff _ _ _).mp h),p.2.2⟩
  have edges (x y u v : X) : link x y u v ↔ ev_link Q x y u v :=
    ⟨fun p B h => p B ((test_iff _).mpr h),fun p B h => p B ((test_iff _).mp h)⟩
  have probes {T U : X → X → Prop} (d : ∀ i j, T i j ↔ U i j) (x z : X) :
      read T x z ↔ rf_reproduce Q U x z := by
    constructor
    · intro h k i j a b
      exact (edges _ _ _ _).mp (h k i j ((d _ _).mpr a) ((d _ _).mpr b))
    intro h k i j a b
    exact (edges _ _ _ _).mpr (h ((d _ _).mp a) ((d _ _).mp b))
  have active (Z : X → X → X → X → Prop) (x y v z : X) :
      action Z x y v z ↔ rf_action Q Z x y v z := by
    have p := probes (T := Z x y) (U := Z x y) (fun _ _ => Iff.rfl)
    constructor
    · rintro ⟨u,h,j⟩
      exact ⟨u,h,fun a b => (p u z).mp j a b⟩
    rintro ⟨u,h,j⟩
    exact ⟨u,h,(p u z).mpr j⟩
  have opposite (Z : X → X → X → X → Prop) (x y z : X) :
      (∃ t, cycle Z x t ∧ inverse (action Z t y) z) ↔ rf_partner Q Z e x y z := by
    constructor
    · rintro ⟨t,c,i⟩
      refine ⟨t,c,?_⟩
      have p := probes (active Z t y)
      rcases i with ⟨b,h⟩|h
      · exact .inl ⟨b,fun j k => (p e z).mp h j k⟩
      exact .inr (fun j k => (p z e).mp h j k)
    rintro ⟨t,c,i⟩
    refine ⟨t,c,?_⟩
    have p := probes (active Z t y)
    rcases i with ⟨b,h⟩|h
    · exact .inl ⟨b,(p e z).mpr h⟩
    exact .inr ((p z e).mpr h)
  have accept (Z : X → X → X → X → Prop) : allowed Z ↔ rax_admits Q e Z := by
    constructor
    · intro h u b
      obtain ⟨⟨t,g,m,j⟩,c⟩ := h u b
      exact ⟨⟨t,fun a l r i => (same_iff _ _ _).mp
        (g _ _ _ _ _ _ _ a l r ((same_iff _ _ _).mpr i)),fun i => m _ _ _ i,
        fun p q => j _ _ _ _ _ _ p q⟩,c⟩
    intro h u b
    obtain ⟨⟨t,g,m,j⟩,c⟩ := h u b
    exact ⟨⟨t,fun _ _ _ _ _ _ _ a l r i => (same_iff _ _ _).mpr
      (g a l r ((same_iff _ _ _).mp i)),fun _ _ _ i => m i,
      fun _ _ _ _ _ _ p q => j p q⟩,c⟩
  constructor
  · rintro ⟨Z,t,k,l⟩
    exact ⟨Z,(accept Z).mp t,fun x y z => (k x y z).trans (probes (active Z x y) e z),
      fun x y z => (l x y z).trans (opposite Z x y z)⟩
  rintro ⟨Z,t,k,l⟩
  exact ⟨Z,(accept Z).mpr t,fun x y z => (k x y z).trans (probes (active Z x y) e z).symm,
    fun x y z => (l x y z).trans (opposite Z x y z).symm⟩

end

/-! ## RowAreaRigidity -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B P : X → X → Prop}
variable {L : X → X → X → Prop}
variable {p r s g : X}
variable {R₀ : X → X → X → X → Prop}
variable {R₁ : X → X → X → X → Prop}

/-- A stationary comparison is unchanged if a different name of the
    moved point is produced. This argument uses no area formula. -/
theorem rax_relabel (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁) (uv : SameRow Q u v)
    (h : rf_reproduce Q (R₀ x y) u z) : rf_reproduce Q (R₁ x y) v z := by
  intro k i j vi kj
  obtain ⟨a,ua⟩ := r.1 x y u
  obtain ⟨b,kb⟩ := r.1 x y k
  have ai := rmv_unique w (rmv_change w (r.2 ua) am_refl am_refl uv am_refl) (s.2 vi)
  have bj := rmv_unique w (r.2 kb) (s.2 kj)
  intro B test t
  have p := (h ua kb) B test t
  have p' := test.1 a b i (fun _ _ g _ => ai g) p
  exact test.2.1 i b j (fun _ _ g _ => bj g) p'

theorem rax_action (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_action Q R₀ x y v z) : rf_action Q R₁ x y v z := by
  obtain ⟨u,vu,back⟩ := h
  obtain ⟨t,vt⟩ := s.1 x y v
  exact ⟨t,vt,rax_relabel w r s (rmv_unique w (r.2 vu) (s.2 vt)) back⟩

theorem rax_read (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_reproduce Q (rf_action Q R₀ x y) a b) :
    rf_reproduce Q (rf_action Q R₁ x y) a b :=
  fun i j => h (rax_action w s r i) (rax_action w s r j)

theorem rax_dual (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_partner Q R₀ e x y z) : rf_partner Q R₁ e x y z := by
  obtain ⟨t,c,i⟩ := h
  refine ⟨t,(raq_cycle w s).mpr ((raq_cycle w r).mp c),?_⟩
  rcases i with ⟨o,g⟩|g
  · exact .inl ⟨o,fun a b => rax_read w r s g a b⟩
  exact .inr (fun a b => rax_read w r s g a b)

/-- Uniqueness by transport of probes, independently of computing any
    determinant or evaluating a power. -/
theorem rax_rigid (w : rw_marked Q e o f M D P)
    {U₀ V₀ : X → X → X → Prop} (p : rax_observe Q e K L) (t : rax_observe Q e U₀ V₀) :
    (∀ x y z, K x y z ↔ U₀ x y z) ∧ (∀ x y z, L x y z ↔ V₀ x y z) := by
  obtain ⟨_,l,h,k⟩ := p
  obtain ⟨_,m,i,j⟩ := t
  have r := (rax_admission w).mp l
  have s := (rax_admission w).mp m
  exact ⟨fun x y z => (h x y z).trans (Iff.trans
      ⟨fun a {_ _ _} b c => rax_read w r s a b c,fun a {_ _ _} b c => rax_read w s r a b c⟩ (i x y z).symm),
    fun x y z => (k x y z).trans (Iff.trans ⟨rax_dual w r s,rax_dual w s r⟩ (j x y z).symm)⟩

end

/-! ## ReturnArithmeticMeasure -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {p q r s n t' q' : X}

/-- The complementary fraction t is obtained by normalizing the product
    of the cross readings. Its complement q is projective quadrance, or
    the spread between the directions represented by x and y. -/
def aq_read (Q : X → X → Prop) (e o x y q t : X) :=
  ∃ a b c d r s, ap_value Q e o x x a ∧ ap_value Q e o y y b ∧
    ap_value Q e o x y c ∧ ap_value Q e o y x d ∧
    am_mul Q e o a b r ∧ am_mul Q e o c d s ∧ ¬ SameRow Q r o ∧
    IntrinsicSum Q q t e ∧ am_mul Q e o t r s

theorem aq_comm (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (rb : Aligned Q e b) : am_mul Q e o b a c := by
  obtain ⟨d,ba,_⟩ := am_total w rb a
  exact am_move w ba am_refl am_refl (az_commute w (ap_star_add w) ba ab)

theorem aq_star (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b) : am_star Q e o a b := by
  obtain ⟨c,_,ac,_⟩ := am_star_total w xy.1
  exact am_star_move w ac am_refl (ap_unique w (ap_swap w xy ac) yx)

theorem aq_star_zero (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) : SameRow Q b o ↔ SameRow Q a o :=
  ⟨am_star_congr w (am_star_rev w ab) am_star_zero,am_star_congr w ab am_star_zero⟩

theorem aq_live (w : rw_marked Q e o f M D P) (ab : am_mul Q e o a b c)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) : ¬ SameRow Q c o :=
  fun h => ((am_zero w ab).mp h).elim na nb

/-- The criterion is independent of the names of the four readings and
    of the products supplied as numerator and denominator. -/
theorem aq_gram (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    aq_read Q e o x y q t ↔
      ¬ SameRow Q r o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o t r s := by
  refine ⟨?_,fun ⟨nr,h,m⟩ => ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,h,m⟩⟩
  rintro ⟨_,_,_,_,_,_,u,v,i,j,l,k,n,h,m⟩
  have left := am_congr w l ab (ap_unique w u xx) (ap_unique w v yy)
  have right := am_congr w k cd (ap_unique w i xy) (ap_unique w j yx)
  exact ⟨fun ro => n (am_trans left ro),h,am_move w m am_refl left right⟩

theorem aq_unique (w : rw_marked Q e o f M D P)
    (h : aq_read Q e o x y q t) (k : aq_read Q e o x y q' t') :
    SameRow Q q q' ∧ SameRow Q t t' := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,m⟩ := h
  obtain ⟨_,sum',m'⟩ := (aq_gram w xx yy xy yx ab cd).mp k
  have rr := am_closed w ab yy.1
  have tt := (am_cancel w nr (aq_comm w m rr) (aq_comm w m' rr)).mpr am_refl
  have h' := (ag_rows w am_refl tt am_refl).mp sum
  exact ⟨(an_group w).cancel (an_swap w h') (an_swap w sum') am_refl,tt⟩

theorem aq_laws (w : rw_marked Q e o f M D P) (h : aq_read Q e o x y q t) :
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
    (SameRow Q t o ↔ ap_value Q e o x y o) ∧
    (SameRow Q q e ↔ ap_value Q e o x y o) := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,m⟩ := h
  have g := an_group w
  have rr := am_closed w ab yy.1
  have sr := am_anti w (aq_star w xx xx) (aq_star w yy yy) ab (aq_comm w ab yy.1)
  have ss := am_anti w (aq_star w xy yx) (aq_star w yx xy) cd cd
  have rt := ad_axis w m
  have rq := az_diff_axis w rt am_unit (an_swap w sum)
  obtain ⟨u,ru,tu,_⟩ := am_star_total w rt
  obtain ⟨v,uv,_⟩ := am_total w ru r
  have sv := am_anti w tu sr m (aq_comm w uv rr)
  have eq := (am_cancel w nr (aq_comm w m rr) (aq_comm w uv rr)).mpr
    (am_star_congr w ss sv am_refl)
  have tt := am_star_move w tu am_refl (am_rev eq)
  obtain ⟨j,_,qj,_⟩ := am_star_total w rq
  obtain ⟨k,jt⟩ := g.reversible.total j t
  have ek := am_star_congr w am_star_one (ap_star_add w qj tt sum jt) am_refl
  have qeq := g.cancel (an_swap w sum) (an_swap w jt) ek
  have orth : SameRow Q t o ↔ ap_value Q e o x y o := by
    constructor
    · intro h
      have so := (am_zero w m).mpr (.inl h)
      have co := ((am_zero w cd).mp so).elim id (aq_star_zero w (aq_star w xy yx)).mp
      exact ap_compat w xy am_refl am_refl co
    intro h
    have so := (am_zero w cd).mpr (.inl (ap_unique w xy h))
    exact ((am_zero w m).mp so).resolve_right nr
  refine ⟨sum,am_star_move w qj am_refl (am_rev qeq),tt,orth,?_⟩
  apply Iff.trans _ orth
  have eo := (g.reversible.zero g.origin e).2
  exact ⟨fun h => g.cancel ((ag_rows w h am_refl am_refl).mp sum) eo am_refl,
    fun h => g.cancel (an_swap w ((ag_rows w am_refl h am_refl).mp sum)) (an_swap w eo) am_refl⟩

/-- Existence and uniqueness on exactly the nonzero-denominator domain. -/
theorem aq_domain (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b) :
    (¬ SameRow Q a o ∧ ¬ SameRow Q b o) ↔ ∃ q t, aq_read Q e o x y q t ∧
      (∀ i j, aq_read Q e o x y i j → SameRow Q i q ∧ SameRow Q j t) ∧
      IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
      (SameRow Q t o ↔ ap_value Q e o x y o) ∧
      (SameRow Q q e ↔ ap_value Q e o x y o) := by
  constructor
  · rintro ⟨na,nb⟩
    obtain ⟨c,xy,_⟩ := ap_total w x y
    obtain ⟨d,yx,_⟩ := ap_total w y x
    obtain ⟨r,ab,_⟩ := am_total w xx.1 b
    obtain ⟨s,cd,_⟩ := am_total w xy.1 d
    have nr := aq_live w ab na nb
    obtain ⟨t,tr⟩ := ap_divide w (am_closed w ab yy.1) (am_closed w cd yx.1) nr
    obtain ⟨q,tq⟩ := (an_group w).reversible.onto t e
    have h : aq_read Q e o x y q t := ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,an_swap w tq,tr⟩
    exact ⟨q,t,h,fun _ _ other => aq_unique w other h,aq_laws w h⟩
  rintro ⟨_,_,⟨_,_,_,_,_,_,u,v,_,_,ab,_,nr,_⟩,_⟩
  exact ⟨fun h => nr ((am_zero w ab).mpr (.inl (am_trans (ap_unique w u xx) h))),
    fun h => nr ((am_zero w ab).mpr (.inr (am_trans (ap_unique w v yy) h)))⟩

theorem aq_diagonal (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (na : ¬ SameRow Q a o) : aq_read Q e o x x o e := by
  obtain ⟨r,aa,_⟩ := am_total w xx.1 a
  exact ⟨a,a,a,a,r,r,xx,xx,xx,xx,aa,aa,aq_live w aa na na,
    ((an_group w).reversible.zero (ra_origin w) e).1,am_one_left⟩

theorem aq_quad (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (ij : am_mul Q e o i j k)
    (ai : am_mul Q e o a i x) (bj : am_mul Q e o b j y)
    (ck : am_mul Q e o c k z) : am_mul Q e o x y z := by
  obtain ⟨u,bu,_⟩ := am_total w (ad_axis w bj) k
  obtain ⟨v,iv,_⟩ := am_total w (ad_axis w ij) y
  obtain ⟨r,ar,_⟩ := am_total w (ad_axis w ab) v
  have uv := az_actions w (ap_star_add w) ij bu bj iv
  have cr := am_compose w ab (am_move w bu am_refl am_refl uv) ar
  exact am_move w (am_compose w ai iv ar) am_refl am_refl (am_congr w cr ck am_refl am_refl)

/-- Scaling the second argument uses the adjoint scalar. -/
theorem aq_second (w : rw_marked Q e o f M D P)
    (yx : ap_value Q e o y x b) (lm : am_star Q e o l m)
    (lx : am_mul Q e o l x u) (mb : am_mul Q e o m b c) :
    ap_value Q e o y u c := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨v,la,_⟩ := am_total w (ad_axis w lx) a
  have vc := am_anti w lm (aq_star w xy yx) la (aq_comm w mb yx.1)
  exact ap_swap w (ap_linear w xy lx la) vc

theorem aq_norm (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (lx : am_mul Q e o l x u)
    (lm : am_star Q e o l m) (norm : am_mul Q e o l m n)
    (na : am_mul Q e o n a b) : ap_value Q e o u u b := by
  obtain ⟨i,mi,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) a
  obtain ⟨j,lj,_⟩ := am_total w (ad_axis w lx) i
  have jb := am_congr w (am_compose w norm mi lj) na am_refl am_refl
  exact ap_linear w (aq_second w xx lm lx mi) lx (am_move w lj am_refl am_refl jb)

/-- Both the numerator and denominator acquire the same nonzero factor. -/
theorem aq_scale (w : rw_marked Q e o f M D P)
    (lx : am_mul Q e o l x u) (nl : ¬ SameRow Q l o)
    (h : aq_read Q e o x y q t) : aq_read Q e o u y q t := by
  obtain ⟨a,b,c,d,r,s,xx,yy,xy,yx,ab,cd,nr,sum,tr⟩ := h
  have rl := ad_axis w lx
  obtain ⟨m,rm,lm,_⟩ := am_star_total w rl
  obtain ⟨n,norm,_⟩ := am_total w rl m
  have rn := am_closed w norm rm
  have nn := aq_live w norm nl (fun h => nl ((aq_star_zero w lm).mp h))
  obtain ⟨a',na',_⟩ := am_total w rn a
  obtain ⟨c',lc',_⟩ := am_total w rl c
  obtain ⟨d',md',_⟩ := am_total w rm d
  obtain ⟨r',rr,_⟩ := am_total w rn r
  obtain ⟨s',ss,_⟩ := am_total w rn s
  obtain ⟨v,tv,_⟩ := am_total w (ad_axis w tr) r'
  have vs := az_actions w (ap_star_add w) rr tv tr ss
  exact ⟨a',b,c',d',r',s',aq_norm w xx lx lm norm na',yy,
    ap_linear w xy lx lc',aq_second w yx lm lx md',am_compose w na' ab rr,
    aq_quad w norm cd lc' md' ss,aq_live w rr nn nr,sum,am_move w tv am_refl am_refl vs⟩

/-- The normalized reading equals the fraction of the self-pairing
    carried by the projection on y. The complementary fraction is
    carried by the orthogonal residual. -/
theorem aq_projection (w : rw_marked Q e o f M D P)
    (h : aq_read Q e o x y q t) (xx : ap_value Q e o x x a) :
    ∃ k u v i j, am_mul Q e o k y u ∧ IntrinsicSum Q u v x ∧
      ap_value Q e o v y o ∧ ap_value Q e o v u o ∧ ap_value Q e o u v o ∧
      ap_value Q e o u u i ∧ ap_value Q e o v v j ∧ IntrinsicSum Q i j a ∧
      am_mul Q e o t a i ∧ am_mul Q e o q a j := by
  have g := an_group w
  have zero := g.reversible.zero g.origin
  obtain ⟨a',b,c,d,r,s,xx',yy,xy,yx,ab',cd,nr,qt,tr⟩ := h
  have ab := am_move w ab' (ap_unique w xx' xx) am_refl am_refl
  have nb : ¬ SameRow Q b o := fun bo => nr ((am_zero w ab).mpr (.inr bo))
  obtain ⟨k,kb⟩ := ap_divide w yy.1 xy.1 nb
  have rk := ad_axis w kb
  obtain ⟨u,ky,_⟩ := am_total w rk y
  obtain ⟨v,uv⟩ := g.reversible.onto u x
  have uy := ap_linear w yy ky kb
  obtain ⟨l,vy,_⟩ := ap_total w v y
  obtain ⟨n,cl⟩ := g.reversible.total c l
  have lo := g.cancel cl (zero c).2 (ap_unique w (ap_add w uy vy uv cl) xy)
  have vy' := ap_compat w vy am_refl am_refl lo
  obtain ⟨m,rm,km,_⟩ := am_star_total w rk
  have vu := aq_second w vy' km ky (am_zero_right w rm)
  have uv' := ap_swap w vu am_star_zero
  obtain ⟨i,ii,_⟩ := ap_total w u u
  obtain ⟨j,jj,_⟩ := ap_total w v v
  have ux := ap_swap w (ap_add w ii vu uv (zero i).2) (aq_star w ii ii)
  have vx := ap_swap w (ap_add w uv' jj uv (zero j).1) (aq_star w jj jj)
  obtain ⟨z,iz⟩ := g.reversible.total i j
  have ij := (ag_rows w am_refl am_refl (ap_unique w (ap_add w ux vx uv iz) xx)).mp iz
  obtain ⟨p,kp,_⟩ := am_total w rk d
  have ki := am_move w kp am_refl am_refl (ap_unique w (ap_linear w yx ky kp) ux)
  have bi : am_mul Q e o b i s := by
    obtain ⟨h,bo,_⟩ := am_total w yy.1 i
    exact am_move w bo am_refl am_refl
      (am_congr w (am_compose w (aq_comm w kb yy.1) ki bo) cd am_refl am_refl)
  obtain ⟨p,tp,_⟩ := am_total w (ad_axis w tr) a
  have bp := aq_comm w (am_compose w tp ab tr) yy.1
  have ti := am_move w tp am_refl am_refl ((am_cancel w nb bp bi).mpr am_refl)
  obtain ⟨m,qm,_⟩ := am_total w (az_diff_axis w (ad_axis w tr) am_unit (an_swap w qt)) a
  have im := ad_right w g (an_swap w qt) ti qm am_one_left
  exact ⟨k,u,v,i,j,ky,uv,vy',vu,uv',ii,jj,ij,ti,
    am_move w qm am_refl am_refl (g.cancel im ij am_refl)⟩

/-- The spread times the product of self-pairings is the Gram determinant.
    This version is division free, with subtraction expressed by addition. -/
theorem aq_spread (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    (∃ t, aq_read Q e o x y q t) ↔
      ¬ SameRow Q r o ∧ ∃ j, am_mul Q e o q r j ∧ IntrinsicSum Q j s r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨nr,qt,tr⟩ := (aq_gram w xx yy xy yx ab cd).mp h
    have rq := az_diff_axis w (ad_axis w tr) am_unit (an_swap w qt)
    obtain ⟨j,qj,_⟩ := am_total w rq r
    exact ⟨nr,j,qj,ad_right w (an_group w) qt qj tr am_one_left⟩
  rintro ⟨nr,j,qj,js⟩
  have g := an_group w
  obtain ⟨t,qt⟩ := g.reversible.onto q e
  have rt := az_diff_axis w (ad_axis w qj) am_unit qt
  obtain ⟨v,tv,_⟩ := am_total w rt r
  have jv := ad_right w g qt qj tv am_one_left
  exact ⟨t,(aq_gram w xx yy xy yx ab cd).mpr
    ⟨nr,qt,am_move w tv am_refl am_refl (g.cancel jv js am_refl)⟩⟩

/-- At a vanishing diagonal reading no positive contact can survive. -/
theorem aq_null (w : rw_marked Q e o f M D P) (h : ap_value Q e o v v o) :
    Origin Q v := by
  intro t vt
  have vo := ap_equal w (fun z => z t vt) h (ap_zero w v)
  exact an_nonisotropic w vt (fun k rk vk => ra_origin w k ((vo k rk).mp vk))

theorem aq_nonnull (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x x a) (na : ¬ SameRow Q a o) : ¬ Origin Q x :=
  fun z => na (ap_unique w h (ap_null w z x))

/-- Nonempty rows are exactly the allowed representatives. -/
theorem aq_range (w : rw_marked Q e o f M D P) :
    (∃ q t, aq_read Q e o x y q t) ↔ ¬ Origin Q x ∧ ¬ Origin Q y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,xx,yy,_,_,ab,_,nr,_⟩
    exact ⟨aq_nonnull w xx (fun h => nr ((am_zero w ab).mpr (.inl h))),
      aq_nonnull w yy (fun h => nr ((am_zero w ab).mpr (.inr h)))⟩
  rintro ⟨nx,ny⟩
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,yy,_⟩ := ap_total w y y
  obtain ⟨q,t,h,_⟩ := (aq_domain w xx yy).mp
    ⟨fun h => nx (aq_null w (ap_compat w xx am_refl am_refl h)),
      fun h => ny (aq_null w (ap_compat w yy am_refl am_refl h))⟩
  exact ⟨q,t,h⟩

/-- Vanishing quadrance detects equality of projective directions,
    including distinct names and distinct nonzero rescalings. -/
theorem aq_zero (w : rw_marked Q e o f M D P) (h : aq_read Q e o x y q t) :
    SameRow Q q o ↔ Aligned Q x y := by
  obtain ⟨nx,ny⟩ := (aq_range w).mp ⟨q,t,h⟩
  constructor
  · intro qo
    obtain ⟨a,xx,_⟩ := ap_total w x x
    obtain ⟨k,u,v,i,j,ky,uv,_,_,_,_,vv,_,_,qj⟩ := aq_projection w h xx
    have jo := (am_zero w qj).mpr (.inl qo)
    have vz := aq_null w (ap_compat w vv am_refl am_refl jo)
    have ux := (an_group w).single ((an_group w).reversible.zero vz u).2 uv
    rcases am_move w ky am_refl am_refl ux with ⟨_,xo⟩|⟨_,_,p,_,yx⟩
    · exact (nx ((am_is_zero w).mpr xo)).elim
    exact total_aligned_flip (p.1.aligned yx)
  intro al
  obtain ⟨H,J,p,yx⟩ := af_orbit w ny nx (total_aligned_flip al)
  obtain ⟨k,ek⟩ := p.1.1 e
  obtain ⟨b,yy,_⟩ := ap_total w y y
  have nb : ¬ SameRow Q b o := fun h => ny (aq_null w (ap_compat w yy am_refl am_refl h))
  exact (aq_unique w h (aq_scale w (am_of p ek yx) (rw_excluded w p ek)
    (aq_diagonal w yy nb))).1

end

/-! ## ReturnArithmeticTables -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {P : X → X → Prop}
variable {L : X → X → X → Prop}

/-- Check both responses on one decoded relation with the same witnesses. -/
def au_fixed (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ o f M D P, rw_marked Q e o f M D P ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z)

/-- Q is used only to identify which face supplied the input. -/
def au_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (Equivalent Q (Links K) ∧ au_fixed (Links K) e K L) ∨
  (Equivalent Q (Links L) ∧ au_fixed (Links L) e K L)

theorem au_transfer (d : Equivalent Q N) (s : au_fixed Q e K L) : au_fixed N e K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := s
  exact ⟨o,f,M,D,P,au_marked d w,fun x y z =>
    (k x y z).trans ⟨au_compact d,au_compact d.reverse⟩,fun x y z =>
    (l x y z).trans ⟨au_partner d,au_partner d.reverse⟩⟩

theorem au_edges (p : ∀ x y z, K x y z ↔ L x y z) (h : KernelEdges K x y) :
    KernelEdges L x y := by
  obtain ⟨a,b,t,u⟩ := h
  exact ⟨a,b,(p _ _ _).mp t,fun c => (p _ _ _).mp (u c)⟩

theorem au_links (p : ∀ x y z, K x y z ↔ L x y z) : Equivalent (Links K) (Links L) :=
  fun _ _ => ⟨fun h => h.imp (au_edges p) (au_edges p),fun h =>
    h.imp (au_edges (fun x y z => (p x y z).symm)) (au_edges (fun x y z => (p x y z).symm))⟩

theorem au_pair (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (Equivalent Q (Links K) ∧ Equivalent (po_flip Q o) (Links L)) ∨
    (Equivalent Q (Links L) ∧ Equivalent (po_flip Q o) (Links K)) := by
  rcases rt_decide w with loop|off
  · obtain ⟨a,b⟩ := (ac_links w).1 loop
    exact .inr ⟨fun x y => (a x y).trans ((au_links l) x y).symm,
      fun x y => (b x y).trans ((au_links k) x y).symm⟩
  obtain ⟨a,b⟩ := (ac_links w).2 off
  exact .inl ⟨fun x y => (a x y).trans ((au_links k) x y).symm,
    fun x y => (b x y).trans ((au_links l) x y).symm⟩

theorem au_criterion : au_solution Q e K L ↔ au_fixed Q e K L := by
  constructor
  · rintro (⟨d,h⟩|⟨d,h⟩)
    · exact au_transfer d.reverse h
    exact au_transfer d.reverse h
  intro h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := h
  rcases au_pair w k l with ⟨d,_⟩|⟨d,_⟩
  · exact .inl ⟨d,au_transfer d ⟨o,f,M,D,P,w,k,l⟩⟩
  exact .inr ⟨d,au_transfer d ⟨o,f,M,D,P,w,k,l⟩⟩

theorem au_build (w : rw_marked Q e o f M D P) :
    au_solution Q e (ac_compact Q e o) (ac_partner Q e o) :=
  au_criterion.mpr ⟨o,f,M,D,P,w,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem au_ready (s : au_solution Q e K L) :
    pure_record_ready K e ∧ pure_record_ready L e := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  have z := ra_origin w
  have v : Origin (po_flip Q o) o := fun _ ⟨_,_,h⟩ => z _ h
  have a : Origin (Links K) o ∧ Origin (Links L) o := by
    rcases au_pair w k l with ⟨r,t⟩|⟨r,t⟩
    · exact ⟨(r.origin _).mp z,(t.origin _).mp v⟩
    exact ⟨(t.origin _).mp v,(r.origin _).mp z⟩
  obtain ⟨⟨u,p,_⟩,⟨b,j,_⟩⟩ := ac_total w e e
  exact ⟨⟨o,a.1,fun y => (k _ _ _).mpr (ac_unit w (ap_zero w y)).1,u,(k _ _ _).mpr p⟩,
    ⟨o,a.2,fun y => (l _ _ _).mpr (ac_unit w (ap_zero w y)).2,b,(l _ _ _).mpr j⟩⟩

end

/-! ## ReturnArithmeticRegister -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f c k l z : X}
variable {G T U V : X → X → Prop}
variable {Y : Type} {E : Y}
variable {L : X → X → X → Prop}

section
variable {Z W : Prop}

theorem au_chain_iff (sol : au_solution Q e K L) (c : pure_chain K L Z W) : W ↔ Z := by
  obtain ⟨k,l⟩ := au_ready sol
  exact ⟨pure_chain_read c,c (fun T => Z → T) id
    (fun _ f p => pure_record_write k (f p)) (fun _ f p => pure_record_write l (f p))⟩

theorem au_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      au_solution G E U V → ∀ T, pure_chain U V Z T → T :=
  fun _ _ _ _ _ sol _ c => (au_chain_iff sol c).mpr proof

theorem au_both (s : au_solution Q e K L) :
    pure_record K (pure_record L Z) ↔ Z :=
  ⟨fun r => pure_record_read (pure_record_read r),fun z =>
    pure_record_write (au_ready s).1 (pure_record_write (au_ready s).2 z)⟩

end

end

/-! ## RowAreaReturn -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o d h k l x y z w t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G P T U V : X → X → Prop}
variable {Y : Type} {E : Y}
variable {L : X → X → X → Prop}
variable {p s : X}

/-- The same mark is retained in the contact presentation and the
    comparison. Neither evaluated table is specified by a formula. -/
def rax_fixed (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (∃ o f M D P, rw_marked Q e o f M D P) ∧ rax_observe Q e K L

def rax_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (Equivalent Q (Links K) ∧ rax_fixed (Links K) e K L) ∨
  (Equivalent Q (Links L) ∧ rax_fixed (Links L) e K L)

theorem rax_fixed_iff : rax_fixed Q e K L ↔ au_fixed Q e K L := by
  constructor
  · rintro ⟨⟨o,f,M,D,P,w⟩,obs⟩
    exact ⟨o,f,M,D,P,w,(rax_formula w).mp obs⟩
  rintro ⟨o,f,M,D,P,w,k,l⟩
  exact ⟨⟨o,f,M,D,P,w⟩,(rax_formula w).mpr ⟨k,l⟩⟩

theorem rax_solution_iff : rax_solution Q e K L ↔ au_solution Q e K L := by
  constructor
  · rintro (⟨d,h⟩|⟨d,h⟩)
    · exact .inl ⟨d,rax_fixed_iff.mp h⟩
    exact .inr ⟨d,rax_fixed_iff.mp h⟩
  rintro (⟨d,h⟩|⟨d,h⟩)
  · exact .inl ⟨d,rax_fixed_iff.mpr h⟩
  exact .inr ⟨d,rax_fixed_iff.mpr h⟩

theorem rax_recover : rax_solution Q e K L ↔ rax_fixed Q e K L :=
  rax_solution_iff.trans (au_criterion.trans rax_fixed_iff.symm)

/-- With one and the same unit mark, admissible outputs agree over all
    witnesses of the condition on rows. -/
theorem rax_same_mark {U₀ V₀ : X → X → X → Prop}
    (s : rax_solution Q e K L) (t : rax_solution Q e U₀ V₀) :
    (∀ x y z, K x y z ↔ U₀ x y z) ∧ (∀ x y z, L x y z ↔ V₀ x y z) := by
  obtain ⟨⟨_,_,_,_,_,w⟩,p⟩ := rax_recover.mp s
  exact rax_rigid w p (rax_recover.mp t).2

/-- Every proved proposition can be recorded in the solution without
    changing its assumptions. -/
theorem rax_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rax_solution G E U V → ∀ T, pure_chain U V Z T → T :=
  fun Y G E U V s => au_register Z proof Y G E U V (rax_solution_iff.mp s)

end

/-! ## InterAlgebra -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B G H J P T U V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}
variable {p q r s n g : X}

/-- The period clause is only used in the contact calculation. -/
theorem dc_erase (g : dc_closed Q e o P) : dc_grid Q e o P := by
  refine ⟨g.1,?_⟩
  intro a al
  rcases g.2 a al with r|⟨H,J,i,p,ei,ia,_,path⟩
  · exact .inl r
  exact .inr ⟨H,J,i,p,ei,ia,path⟩

theorem dc_forget (w : dc_marked Q e o f M D P) : dc_raw Q e o f M D P := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  exact ⟨sym,m,oe,q,d,fe,s,dc_erase g⟩

theorem dc_ra_step (w : dc_marked Q e o f M D P) : pmx_step Q e o M :=
  dc_step (dc_forget w)

theorem dc_ra_axis (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a :=
  dc_raw_axis (dc_forget w) ax

theorem dc_ra_origin (w : dc_marked Q e o f M D P) : Origin Q o :=
  dc_origin (dc_forget w)

theorem dc_ra_joint (w : dc_marked Q e o f M D P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y :=
  il_joint (dc_live (dc_forget w))

theorem dc_am_exact (w : dc_marked Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ p

theorem dc_am_one_live (w : dc_marked Q e o f M D P) : ¬ SameRow Q e o :=
  dc_excluded (dc_forget w) (sc_refl Q) rfl

theorem dc_am_both (w : dc_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (eb : H e b)
    (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y u v, B x u → J y v → (SameRow Q x y ↔ SameRow Q u v)) := by
  have r := dc_faithful (dc_forget w) p q ea eb ab
  constructor
  · intro x y u v xu yv
    refine ⟨r.1 _ _ _ _ xu yv,?_⟩
    intro h
    obtain ⟨t,yt⟩ := p.1.1 y
    exact (ge_rows p xu yt).mpr (am_trans h (am_rev (r.1 _ _ _ _ yt yv am_refl)))
  intro x y u v xu yv
  obtain ⟨t,tv⟩ := p.2.1.2.1 v
  have ty := r.2 _ _ _ tv yv
  exact ⟨fun xy => (ge_rows (sc_swap w.1 p) xu tv).mp (am_trans xy (am_rev ty)),
    fun uv => am_trans ((ge_rows (sc_swap w.1 p) xu tv).mpr uv) ty⟩

theorem dc_am_congr (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (n : am_mul Q e o b y v) (ab : SameRow Q a b) (xy : SameRow Q x y) :
    SameRow Q u v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩ <;> rcases n with ⟨bo,vo⟩|⟨H,J,q,eb,yv⟩
  · exact am_trans uo (am_rev vo)
  · exact (dc_excluded (dc_forget w) (dc_am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (dc_excluded (dc_forget w) (dc_am_exact w p) ea (am_trans ab bo)).elim
  exact (dc_faithful (dc_forget w) (dc_am_exact w p) (dc_am_exact w q) ea eb ab).1 _ _ _ _ xu yv xy

theorem dc_am_move (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    am_mul Q e o b y v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩
  · exact .inl ⟨am_trans (am_rev ab) ao,am_trans (am_rev uv) uo⟩
  obtain ⟨H,h,s⟩ := am_full (dc_am_exact w p)
  exact am_of h (s _ _ _ _ ea am_refl ab) (s _ _ _ _ xu xy uv)

theorem dc_am_one_right (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a e a := by
  rcases dc_ra_axis w ax with z|⟨H,J,p,ea⟩
  · exact .inl ⟨z,z⟩
  exact am_of p ea ea

theorem dc_am_total (w : dc_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ u, am_mul Q e o a x u ∧ ∀ v, am_mul Q e o a x v → SameRow Q v u := by
  suffices ∃ u, am_mul Q e o a x u by
    obtain ⟨u,m⟩ := this
    exact ⟨u,m,fun _ n => dc_am_congr w n m am_refl am_refl⟩
  rcases dc_ra_axis w ra with z|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨z,am_refl⟩⟩
  obtain ⟨u,xu⟩ := p.1.1 x
  exact ⟨u,am_of p ea xu⟩

theorem dc_am_null (w : dc_marked Q e o f M D P) : Aligned Q e o :=
  rw_align (zero_axis (dc_ra_origin w))

theorem dc_am_is_zero (w : dc_marked Q e o f M D P) : Origin Q x ↔ SameRow Q x o :=
  ⟨fun h t => ⟨fun f => (h t f).elim,fun f => (dc_ra_origin w t f).elim⟩,
   fun r t f => dc_ra_origin w t ((r t).mp f)⟩

theorem dc_am_fixed_zero (w : dc_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : H x y) : SameRow Q x o ↔ SameRow Q y o :=
  (dc_am_is_zero w).symm.trans ((sc_origin p xy).trans (dc_am_is_zero w))

theorem dc_am_closed (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (r : Aligned Q e x) : Aligned Q e y := by
  rcases m with ⟨_,yo⟩|⟨_,_,p,_,xy⟩
  · exact am_along (dc_am_null w) (am_rev yo)
  exact (p.1.2.2 xy e).mp r

theorem dc_am_zero (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x y) :
    SameRow Q y o ↔ SameRow Q a o ∨ SameRow Q x o := by
  rcases m with ⟨ao,yo⟩|⟨H,J,p,ea,xy⟩
  · exact ⟨fun _ => .inl ao,fun _ => yo⟩
  have h := dc_am_exact w p
  have z := dc_am_fixed_zero w h xy
  exact ⟨fun k => .inr (z.mpr k),fun k => z.mp (k.resolve_left (dc_excluded (dc_forget w) h ea))⟩

theorem dc_am_zero_right (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a o o := by
  obtain ⟨u,m,_⟩ := dc_am_total w ax o
  exact dc_am_move w m am_refl am_refl ((dc_am_zero w m).mpr (.inr am_refl))

theorem dc_am_compose (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (ay : am_mul Q e o a y z) :
    am_mul Q e o c x z := by
  rcases ay with ⟨ao,zo⟩|⟨H,J,p,ea,yz⟩
  · exact .inl ⟨(dc_am_zero w ab).mpr (.inl ao),zo⟩
  have h := dc_am_exact w p
  rcases bx with ⟨bo,yo⟩|⟨A,B,q,eb,xy⟩
  · exact .inl ⟨(dc_am_zero w ab).mpr (.inr bo),(dc_am_fixed_zero w h yz).mp yo⟩
  obtain ⟨t,bt⟩ := h.1.1 b
  have tc := dc_am_congr w (am_of h ea bt) ab am_refl am_refl
  have comp : am_mul Q e o t x z :=
    am_of (sc_join (dc_am_exact w q) h) ⟨b,eb,bt⟩ ⟨y,xy,yz⟩
  exact dc_am_move w comp tc am_refl am_refl

theorem dc_am_cancel (w : dc_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,_,p,ea,xu⟩ := m.resolve_left (fun h => na h.1)
  obtain ⟨_,_,q,eb,yv⟩ := n.resolve_left (fun h => na h.1)
  exact (dc_am_both w (dc_am_exact w p) (dc_am_exact w q) ea eb am_refl).1 _ _ _ _ xu yv

theorem dc_am_reverse (w : dc_marked Q e o f M D P) (m : am_mul Q e o a b e) :
    am_mul Q e o b a e := by
  obtain ⟨H,J,p,ea,be⟩ := m.resolve_left (fun h => dc_am_one_live w h.2)
  exact am_of (rb_shift_back (dc_am_exact w p)) be ea

theorem dc_am_inverse_iff (w : dc_marked Q e o f M D P) :
    ls_inverse Q e a b ↔ am_mul Q e o a b e :=
  ⟨Or.inr,fun h => h.resolve_left (fun z => dc_am_one_live w z.2)⟩

theorem dc_am_inverse (w : dc_marked Q e o f M D P)
    (ax : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ b, Aligned Q e b ∧ ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ z, am_mul Q e o a z e → SameRow Q z b) ∧
      ∀ z, am_mul Q e o z a e → SameRow Q z b := by
  obtain ⟨H,J,p,ea⟩ := (dc_ra_axis w ax).resolve_left na
  obtain ⟨b,be⟩ := p.1.2.1 e
  have r := rb_shift_back p
  have inv : am_mul Q e o a b e := am_of p ea be
  exact ⟨b,r.1.aligned be,dc_excluded (dc_forget w) r be,(dc_am_inverse_iff w).mpr inv,
    inv,dc_am_reverse w inv,fun _ h => (dc_am_cancel w na h inv).mpr am_refl,
    fun _ h => (dc_am_cancel w na (dc_am_reverse w h) inv).mpr am_refl⟩

theorem dc_am_star_rev (w : dc_marked Q e o f M D P) (s : am_star Q e o a b) :
    am_star Q e o b a := by
  rcases s with ⟨ao,bo⟩|⟨H,J,p,ea,be⟩
  · exact .inl ⟨bo,ao⟩
  exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap w.1 (dc_am_exact w p))),be,ea⟩

theorem dc_am_star_axis (w : dc_marked Q e o f M D P) (s : am_star Q e o a b) :
    Aligned Q e a := by
  rcases s with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (dc_am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem dc_am_star_congr (w : dc_marked Q e o f M D P) (s : am_star Q e o a x)
    (t : am_star Q e o b y) (ab : SameRow Q a b) : SameRow Q x y := by
  rcases s with ⟨ao,xo⟩|⟨A,B,p,ea,xe⟩ <;> rcases t with ⟨bo,yo⟩|⟨H,J,q,eb,ye⟩
  · exact am_trans xo (am_rev yo)
  · exact (dc_excluded (dc_forget w) (dc_am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (dc_excluded (dc_forget w) (dc_am_exact w p) ea (am_trans ab bo)).elim
  exact (dc_faithful (dc_forget w) (dc_am_exact w p) (dc_am_exact w q) ea eb ab).2 _ _ _ xe ye

theorem dc_am_star_total (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_star Q e o a b ∧ am_star Q e o b a ∧
      ∀ c, am_star Q e o a c → SameRow Q c b := by
  suffices ∃ b, am_star Q e o a b by
    obtain ⟨b,s⟩ := this
    have r := dc_am_star_rev w s
    exact ⟨b,dc_am_star_axis w r,s,r,fun _ h => dc_am_star_congr w h s am_refl⟩
  rcases dc_ra_axis w ax with ao|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨ao,am_refl⟩⟩
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,.inr ⟨H,J,pmv_of p,ea,be⟩⟩

theorem dc_am_star_move (w : dc_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : am_star Q e o x y := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · exact .inl ⟨am_trans (am_rev ax) ao,am_trans (am_rev by') bo⟩
  obtain ⟨H,h,u⟩ := am_full (dc_am_exact w p)
  obtain ⟨J,j,v⟩ := am_full (sc_swap w.1 h)
  exact .inr ⟨H,J,pmv_of (sc_swap w.1 j),u _ _ _ _ ea am_refl ax,v _ _ _ _ be by' am_refl⟩

theorem dc_am_adjoint (w : dc_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Q u y ↔ Q x v := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · have zu := (dc_am_is_zero w).mpr ((dc_am_zero w ax).mpr (.inl ao))
    have zv := (dc_am_is_zero w).mpr ((dc_am_zero w by').mpr (.inl bo))
    exact ⟨fun h => (zu _ h).elim,fun h => (zv _ (w.1 _ _ h)).elim⟩
  have h := dc_am_exact w p
  obtain ⟨r,xr⟩ := h.1.1 x
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  have ur := dc_am_congr w ax (am_of h ea xr) am_refl am_refl
  have vt := dc_am_congr w by' (am_of (rb_shift_back (sc_swap w.1 h)) be ty) am_refl am_refl
  exact (ur y).trans ((h.2.2 xr ty).symm.trans (rw_column w.1 vt).symm)

theorem dc_am_character (w : dc_marked Q e o f M D P) (ra : Aligned Q e a) :
    am_star Q e o a b ↔ ∀ x u, am_mul Q e o a x u → (Q u e ↔ Q x b) := by
  constructor
  · exact fun s _ _ m => dc_am_adjoint w s m (dc_am_one_right w (dc_am_star_axis w (dc_am_star_rev w s)))
  intro test
  obtain ⟨c,rc,s,_⟩ := dc_am_star_total w ra
  apply dc_am_star_move w s am_refl
  intro x
  obtain ⟨u,m,_⟩ := dc_am_total w ra x
  have cb := (dc_am_adjoint w s m (dc_am_one_right w rc)).symm.trans (test x u m)
  exact ⟨fun h => w.1 _ _ (cb.mp (w.1 _ _ h)),fun h => w.1 _ _ (cb.mpr (w.1 _ _ h))⟩

theorem dc_am_anti (w : dc_marked Q e o f M D P) (sa : am_star Q e o a u)
    (sb : am_star Q e o b v) (ab : am_mul Q e o a b c) (vu : am_mul Q e o v u t) :
    am_star Q e o c t := by
  have rb := dc_am_star_axis w sb
  apply (dc_am_character w (dc_am_closed w ab rb)).mpr
  intro x z m
  obtain ⟨y,bx,_⟩ := dc_am_total w rb x
  obtain ⟨r,ay,_⟩ := dc_am_total w (dc_am_star_axis w sa) y
  have zr := dc_am_congr w m (dc_am_compose w ab bx ay) am_refl am_refl
  exact (zr e).trans (((dc_am_character w (dc_am_star_axis w sa)).mp sa y r ay).trans
    (dc_am_adjoint w sb bx vu))

theorem dc_rs_step (w : dc_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem dc_rs_active (w : dc_marked Q e o f M D P) (z : Origin Q o) (ax : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ax with r|⟨H,J,p,ea⟩
  · exact (na (fun k hk => z k ((r k).mpr hk))).elim
  exact ⟨H,J,dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J p,ea⟩

theorem dc_rs_back (w : dc_marked Q e o f M D P) (z : Origin Q o) : sx_quiet Q f e := by
  have sym := w.1
  have quiet := w.2.2.2.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨_,_,m,ea⟩ := dc_rs_active w z (rw_align ra)
    (fun za => za b ((d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

theorem dc_rs_line (w : dc_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    sx_quiet Q f x ↔ Aligned Q e x := by
  have step := dc_rs_step w
  have back := dc_rs_back w z
  have act {a : X} (al : Aligned Q e a) (na : ¬ Origin Q a) := dc_rs_active w z al na
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have nf : ¬ Origin Q f := fun h => pmx_live sym step ((d.origin fe).mp h)
  have contact := (pmx_contact sym step q).2
  have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
    have sm := m.2.2 nf ij oe (fun w rw =>
      ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
    exact fun w rw h => back w rw ((sm w rw).mp h)
  have pin {i j} (ij : M i j) (ie : Q i e) (fj : sx_quiet Q f j) :=
    ((s _ _ ij).resolve_left (fun ⟨t,rt,jt⟩ => (contact _ _ ij).mp ie t rt jt)).2.resolve_right
      (fun ⟨t,_,_,rt,jt,_⟩ => fj t rt jt)
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨_,_,p,et⟩ := act (rw_align rt) (fun h => h x (sym _ _ xt))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      obtain ⟨v,bv⟩ := m.1 b
      exact (p.2.1.2.2 bx e).mp (pin bv be (silent bv fb))
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jo⟩ := m.2.1 o
    have ie := (contact _ _ ix).mpr ex
    have je := (contact _ _ jo).mpr (fun t _ => z t)
    have ij := dc_touch (dc_erase g) (pin ix ie fx) (pin jo je (fun t _ => z t)) ie je
    exact ⟨o,zero_axis z,fun t => (pmx_row sym m ix jo ij t).symm⟩
  intro ex
  rcases dc_axes (dc_erase g) ex with r|⟨_,_,p,ex'⟩
  · exact fun t _ h => z t ((r t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym (dc_axes (dc_erase g))
    (ge_off sym nf q) p) ex' back

theorem dc_rs_turns (w : dc_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    ∃ b V, Bridge Q Q V ∧ V x b ∧ Aligned Q e b := by
  have sym := w.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have src (y : X) (ye : Q y e) :
      ∃ a V, Bridge Q Q V ∧ V y a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨u,yu⟩ := w.2.1.1 y
    have silent := ((pmx_contact sym (dc_rs_step w) w.2.2.2.1).2 _ _ yu).mp ye
    rcases ((w.2.2.2.2.2.2.1 _ _ yu).resolve_left
      (fun ⟨t,rt,ut⟩ => silent _ rt ut)).2 with al|⟨_,a,V,_,_,v,ya,ea⟩
    · exact ⟨y,_,ident,rfl,dc_rs_active w z al (fun h => h e ye)⟩
    exact ⟨a,V,v,ya,dc_rs_active w z ea (fun h => (v.origin ya).mpr h e ye)⟩
  obtain ⟨y,xy⟩ := d.left x
  rcases pmx_decide sym (dc_rs_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · obtain ⟨_,_,p,et⟩ := dc_rs_active w z (rw_align rt) (fun h => h y (sym _ _ yt))
    obtain ⟨b,V,v,yb,eb⟩ := lc_touch sym src p et yt
    exact ⟨b,_,rr_compose d v,⟨y,xy,yb⟩,eb⟩
  exact ⟨x,_,ident,rfl,(dc_rs_line w z x).mp (rr_quiet d.flip fe xy ey)⟩

theorem dc_rs_pair (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : sc_pair Q H J) :
    pmx_map Q H := by
  have s := sx_graph w.1 z (pmx_live w.1 (dc_rs_step w))
  exact pmx_of (parallel_under s.reverse (sc_link w.1 s p).parallel)

theorem dc_rs_move (w : dc_marked Q e o f M D P) (z : Origin Q o)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨H,J,p,pa⟩
  · have zx := (d.origin xa).mpr (fun k h => z k ((r k).mpr h))
    exact ⟨_,rs_same Q,fun k => ⟨fun h => (z k h).elim,fun h => (zx k h).elim⟩⟩
  have h := dc_rs_pair w z (dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J p)
  obtain ⟨u,ou⟩ := d.left o
  have zu := (d.origin ou).mp z
  have uo : SameRow Q u o := fun k => ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩
  exact ⟨_,pmx_push d.flip (pmx_join (rs_same Q) (pmx_join w.2.1 h)),u,a,ou,xa,
    o,uo,e,w.2.2.1,pa⟩

theorem dc_rs_aligned (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf : ¬ Origin Q f := fun h => pmx_live w.1 (dc_rs_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((dc_rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (dc_rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

theorem dc_rs_spread (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := dc_rs_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

theorem dc_rs_rigid (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases dc_rs_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ex with r|⟨_,_,p,px⟩
  · exact fun k => (r k).symm.trans (pmx_row w.1 m oo xy r k)
  apply False.elim
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases dc_rs_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

theorem dc_rs_normal (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    ∃ H, pmx_map Q H ∧ ∀ x y, Chain H N x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := dc_rs_move w z a
  have n := pmx_join t p
  have oo : Chain T N o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (dc_rs_aligned w z n oo be)
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) eb with r|⟨H,J,h,hb⟩
  · have row := pmx_row w.1 n oo be r
    exact False.elim (pmx_live w.1 (dc_rs_step w) fun v ev => z v ((row v).mpr ev))
  have pair := dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J h
  obtain ⟨u,ou⟩ := pair.1.1 o
  have zu := (sc_origin pair ou).mp z
  obtain ⟨G,g,sat⟩ := ge_saturate pair
  have l := dc_rs_pair w z g
  have hold : G o o := sat _ _ _ ou (fun k =>
    ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩)
  have gb : G e b := sat _ _ _ hb (fun _ => Iff.rfl)
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨c,⟨i,xi,ic⟩,cy⟩
  exact dc_rs_rigid w z (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,gb,be⟩ ⟨i,xi,c,ic,cy⟩

theorem dc_rs_reflect (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    Generation.Parallel Q N := by
  obtain ⟨H,h,fix⟩ := dc_rs_normal w z p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

theorem dc_rsl_nf (w : dc_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (dc_ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem dc_rsl_orbit (w : dc_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := dc_rs_turns w (dc_ra_origin w) x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := dc_rs_active w (dc_ra_origin w) ea (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := dc_rs_active w (dc_ra_origin w) eb (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem dc_rsl_reverse (w : dc_marked Q e o f M D P) (ny : ¬ Origin Q y) (h : sx_quiet Q x y) :
    sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := dc_rsl_orbit w ny (fun z => z x (w.1 _ _ xt)) (rw_align rt)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (w.1 _ _ ((row y).mpr (((sc_swap w.1 m).2.2 bx yt).mpr xt)))

theorem dc_rsl_perp (w : dc_marked Q e o f M D P) (x : X) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  obtain ⟨a,_,d,xa,ea⟩ := dc_rs_turns w (dc_ra_origin w) x
  obtain ⟨k,kf⟩ := d.right f
  exact ⟨k,fun z => dc_rsl_nf w ((d.origin kf).mp z),
    rr_quiet d.flip kf xa ((dc_rs_line w (dc_ra_origin w) a).mpr ea)⟩

theorem dc_rsl_test (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  obtain ⟨a,_,d,ka,ea⟩ := dc_rs_turns w (dc_ra_origin w) k
  obtain ⟨y,xy⟩ := d.left x
  obtain ⟨H,J,p,ha⟩ := dc_rs_active w (dc_ra_origin w) ea (fun z => nk ((d.origin ka).mpr z))
  rcases pmx_decide w.1 (dc_ra_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · have at' := total_aligned_flip ((p.1.2.2 ha t).mp (total_aligned_flip (rw_align rt)))
    obtain ⟨v,tv⟩ := d.right t
    exact .inl (rw_hit w.1 (rw_line.mpr ((ir_aligned d ka tv).mpr at')) ((d.edge xy tv).mpr yt))
  right
  apply rr_quiet d.flip ka xy
  intro t rt yt
  obtain ⟨u,ru,r⟩ := total_aligned_flip ((p.1.2.2 ha t).mpr (total_aligned_flip (rw_align rt)))
  exact ey u ru ((rw_column w.1 r).mpr yt)

theorem dc_rsl_move (w : dc_marked Q e o f M D P) (x : X) :
    ∃ T, Generation.Parallel Q T ∧ T o x := by
  obtain ⟨_,m,ox⟩ := dc_rs_move w (dc_ra_origin w) x
  exact ⟨_,dc_rs_reflect w (dc_ra_origin w) m,ox⟩

theorem dc_rsl_join (w : dc_marked Q e o f M D P) (x y : X) :
    ∃ k, ¬ Origin Q k ∧ Same Q k x y := by
  obtain ⟨_,m,ox⟩ := dc_rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := dc_rsl_perp w z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (dc_ra_origin w c h).elim,fun h => (kz c rc h).elim⟩)⟩

theorem dc_rsl_reverse_line (w : dc_marked Q e o f M D P) (x : X) :
    sx_quiet Q e x ↔ Aligned Q f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (dc_ra_step w) ((d.origin ea).mpr z)
  have read (y : X) : sx_quiet Q e y ↔ Aligned Q a y := by
    obtain ⟨b,by'⟩ := d.right y
    apply Iff.trans _ ((dc_rs_line w (dc_ra_origin w) b).trans (ir_aligned d ea by'))
    exact ⟨rr_quiet d.flip fe by',rr_quiet d fe by'⟩
  obtain ⟨_,_,p,af⟩ := dc_rsl_orbit w na (dc_rsl_nf w) ((read f).mp w.2.2.2.1)
  apply (read x).trans
  exact ⟨fun h => total_aligned_flip ((p.1.2.2 af x).mp (total_aligned_flip h)),
    fun h => total_aligned_flip ((p.1.2.2 af x).mpr (total_aligned_flip h))⟩

theorem dc_rsl_detect (w : dc_marked Q e o f M D P)
    (hit : ∃ t, Radial Q e t ∧ Q k t) : Detects Q f k := by
  intro a off b ab
  have fa : sx_quiet Q f a := fun t r => off t (.inl r)
  have ka : sx_quiet Q k a := fun t r => off t (.inr r)
  obtain ⟨_,_,p,ea⟩ := dc_rs_active w (dc_ra_origin w) ((dc_rs_line w (dc_ra_origin w) a).mp fa)
    (fun z => z b ab)
  obtain ⟨t,rt,kt⟩ := hit
  have ak := dc_rsl_reverse w (fun z => z b ab) ka
  have sk := rsl_read w.1 (rb_shift_back p) ea (show Same Q a o k from
    fun t r => ⟨fun h => (dc_ra_origin w t h).elim,fun h => (ak t r h).elim⟩)
  exact dc_ra_origin w t ((sk t rt).mpr kt)

theorem dc_rsl_meet (w : dc_marked Q e o f M D P)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t) (uf : Q u f) (x : X) :
    ∃ b, Q b f ∧ Same Q k x b := by
  have ho := dc_ra_origin w
  obtain ⟨T,q,ou⟩ := dc_rsl_move w u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : sx_quiet Q f a) (ya : Same Q k y a) :
      ∃ b, Q b f ∧ Same Q k x b := by
    obtain ⟨b,ab⟩ := q.total a
    have ub := (q.compare (dc_rsl_nf w) ou ab).mp
      (fun t r => ⟨fun h => (ho t h).elim,fun h => (fa t r h).elim⟩)
    exact ⟨b,(ub f (.inl rfl)).mp uf,(q.compare nk yx ab).mp ya⟩
  rcases dc_rsl_test w nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    obtain ⟨_,_,m,kb⟩ := dc_rsl_orbit w nk (fun h => h _ (w.1 _ _ yb)) (rw_align rb)
    obtain ⟨v,tv⟩ := m.2.1.1 t
    have ev := (m.2.1.2.2 tv e).mp (rw_align rt)
    have vb := w.1 _ _ ((m.2.2 kb tv).mp kt)
    exact finish ((dc_rs_line w ho v).mpr ev)
      (rsl_read w.1 (rb_shift_back m) kb (rb_shift_meet w.1 yb vb))
  exact finish (fun t _ => ho t)
    (fun t r => ⟨fun h => (quiet t r h).elim,fun h => (ho t h).elim⟩)

theorem dc_rsl_fixed (w : dc_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e) (xf : Q x f) (xy : N x y)
    (same : SameRow Q x y) : False := by
  obtain ⟨k,nk,kx⟩ := dc_rsl_perp w x
  have low : Same Q k o x := fun t r =>
    ⟨fun h => (dc_ra_origin w t h).elim,fun h => (kx t r h).elim⟩
  have high := (p.compare nk oe xy).mp low
  have ke : sx_quiet Q k e :=
    fun t r et => kx t r ((same t).mpr ((high t r).mp et))
  have ek := dc_rsl_reverse w (pmx_live w.1 (dc_ra_step w)) ke
  obtain ⟨_,_,h,fk⟩ := dc_rsl_orbit w (dc_rsl_nf w) nk ((dc_rsl_reverse_line w _).mp ek)
  have sk := rsl_read w.1 (rb_shift_back h) fk low
  exact dc_ra_origin w f ((sk f (.inl rfl)).mpr xf)

theorem dc_rsl_slide (w : dc_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e)
    (uv : N u v) (uf : Q u f) (vf : Q v f) : Slide Q f N := by
  have nf := dc_rsl_nf w
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := dc_rsl_join w x y
  rcases pmx_decide w.1 (dc_ra_step w) w.2.2.2.1 k with hit|quiet
  · obtain ⟨b,bf,r⟩ := dc_rsl_meet w nk hit uf x
    obtain ⟨z,bz⟩ := p.total b
    have low := (p.compare nk xy bz).mp r
    have bk : Same Q k b z := link (flip r) (link s low)
    have zf := (rb_shift_row w.1 p (fun _ => ⟨u,v,uv,uf,vf⟩) bz).mp bf
    have high := rb_shift_meet w.1 bf zf
    obtain ⟨_,move,mb⟩ := dc_rsl_move w b
    have same := detects_row (dc_rsl_detect w hit)
      w.1 (dc_ra_origin w) nf nk move mb high bk
    exact (dc_rsl_fixed w p oe bf bz same).elim
  obtain ⟨_,_,m,fk⟩ := dc_rsl_orbit w nf nk ((dc_rsl_reverse_line w _).mp quiet)
  exact rsl_read w.1 (rb_shift_back m) fk s

theorem dc_rsl_unit (w : dc_marked Q e o f M D P) :
    ∃ N, Slide Q f N ∧ N o e := by
  have ho := dc_ra_origin w
  have nf := dc_rsl_nf w
  have p := dc_rs_reflect w ho w.2.1
  have oe := w.2.2.1
  obtain ⟨a,ae⟩ := (pmx_contact w.1 (dc_ra_step w) w.2.2.2.1).1
  obtain ⟨x,xa⟩ := w.2.2.2.2.1.right a
  have xf := (w.2.2.2.2.1.edge xa w.2.2.2.2.2.1).mpr ae
  obtain ⟨b,bx⟩ := p.onto x
  have pos : ¬ sx_quiet Q f b := by
    intro q
    have s : Same Q f o b := fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact dc_rs_back w ho f (.inl rfl) (((p.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (dc_rsl_test w nf b).resolve_right pos
  obtain ⟨V,U,d,ft⟩ := dc_rsl_orbit w nf (fun h => h _ (w.1 _ _ bt)) (rw_align r)
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := p.total z
  have du := sc_swap w.1 d
  have zt := (du.2.2 xz ft).mp xf
  have bz := rsl_read w.1 (rb_shift_back d) ft (rb_shift_meet w.1 bt zt)
  obtain ⟨i,oi⟩ := du.1.1 o
  have hi := (sc_origin du oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate du
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun k => ⟨fun h => (hi k h).elim,fun h => (ho k h).elim⟩)
  have slide := chain_parallel (dc_rs_reflect w ho (dc_rs_pair w ho m)) p
  have ue : Chain N M o e := ⟨o,oo,oe⟩
  have xy : Chain N M x y := ⟨z,sat _ _ _ xz am_refl,zy⟩
  exact ⟨_,dc_rsl_slide w slide ue xy xf (((p.compare nf bx zy).mp bz f (.inl rfl)).mp xf),ue⟩

theorem dc_rsl_axis (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := dc_ra_origin w
  rcases dc_ra_axis w al with r|⟨U,V,d,ea⟩
  · exact ⟨_,⟨dc_rs_reflect w ho (rs_same Q),fun h t _ => h t⟩,am_rev r⟩
  have na := fun h => pmx_live w.1 (dc_ra_step w) ((sc_origin d ea).mpr h)
  have ak := dc_rsl_reverse w na (x:=k) (fun t rt h => ho t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (rw_align rt)))
    exact ak v rv (w.1 _ _ ((row k).mpr (w.1 _ _ kt)))
  obtain ⟨_,_,p,fk⟩ := dc_rsl_orbit w (dc_rsl_nf w) nk ((dc_rsl_reverse_line w k).mp ek)
  obtain ⟨T,s,oe⟩ := dc_rsl_unit w
  have sk : Slide Q k T :=
    ⟨s.toParallel,fun h => rsl_read w.1 p fk (s.along h)⟩
  obtain ⟨i,oi⟩ := d.1.1 o
  have hi := (sc_origin d oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate d
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun t => ⟨fun h => (hi t h).elim,fun h => (ho t h).elim⟩)
  have q := dc_rs_reflect w ho (dc_rs_pair w ho m)
  exact ⟨_,via_motion (parallel_reverse q) nk sk,o,e,oo,oe,sat _ _ _ ea am_refl⟩

theorem dc_rsl_begin (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := dc_ra_origin w
  obtain ⟨b,V,d,ab,al⟩ := dc_rs_turns w ho a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  have h := (d.origin ot).mp ho
  have same : SameRow Q t o := fun i => ⟨fun u => (h i u).elim,fun u => (ho i u).elim⟩
  have jb : Same Q j o b := fun i r => (same i).symm.trans (d.same kj ot ab ka i r)
  obtain ⟨T,s,ob⟩ := dc_rsl_axis w (fun h => nk ((d.origin kj).mpr h)) al jb
  have sl : Slide Q j (Chain (SameRow Q) T) := by
    refine ⟨chain_parallel (dc_rs_reflect w ho (rs_same Q)) s.toParallel,?_⟩
    rintro _ _ ⟨_,r,t⟩ i ri
    exact (r i).trans (s.along t i ri)
  exact ⟨_,via_slide d kj sl,t,b,ot,⟨o,same,ob⟩,ab⟩

theorem dc_ra_slides (w : dc_marked Q e o f M D P) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := dc_rsl_move w x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := dc_rsl_begin w nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

theorem dc_af_orbit (w : dc_marked Q e o f M D P)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (al : Aligned Q a b) :
    ∃ H J, sc_pair Q H J ∧ H a b := by
  have z := dc_ra_origin w
  obtain ⟨u,V,d,au,eu⟩ := dc_rs_turns w z a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨_,_,p,x⟩ := dc_rs_active w z eu (fun h => na ((d.origin au).mpr h))
  have ev := total_aligned_flip ((p.1.2.2 x v).mpr
    (total_aligned_flip ((ir_aligned d au bv).mp al)))
  obtain ⟨_,_,q,y⟩ := dc_rs_active w z ev (fun h => nb ((d.origin bv).mpr h))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back p) q),u,v,au,bv,e,x,y⟩

theorem dc_af_change (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  obtain ⟨_,_,p,ab⟩ := dc_af_orbit w na nb al
  constructor
  · intro s t rt
    obtain ⟨v,rv,tv⟩ := total_aligned_flip
      ((p.1.2.2 ab t).mp (total_aligned_flip (rw_align rt)))
    exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))
  intro s t rt
  obtain ⟨v,rv,tv⟩ := total_aligned_flip
    ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))

theorem dc_af_back (w : dc_marked Q e o f M D P) (nb : ¬ Origin Q b)
    (ab : sx_quiet Q a b) : sx_quiet Q b a := by
  intro t rt at'
  obtain ⟨_,_,p,bt⟩ := dc_af_orbit w nb (fun h => h a (w.1 _ _ at')) (rw_align rt)
  obtain ⟨u,ua⟩ := p.2.1.2.1 a
  obtain ⟨v,rv,row⟩ := total_aligned_flip (p.2.1.aligned ua)
  exact ab v rv (w.1 _ _ ((row b).mpr (((sc_swap w.1 p).2.2 ua bt).mpr at')))

theorem dc_af_shorten (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a)
    (nu : ¬ Origin Q u) (ua : sx_quiet Q u a) (ub : sx_quiet Q u b) :
    Aligned Q a b := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  obtain ⟨k,V,d,uk,ek⟩ := dc_rs_turns w z u
  have nk : ¬ Origin Q k := fun h => nu ((d.origin uk).mpr h)
  have turn := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have shift {x y i} (xy : V x y) (iy : D i y) (ux : sx_quiet Q u x) :
      Aligned Q e i := by
    have ky := rr_quiet d uk xy ux
    have s : Same Q k o y :=
      fun t rt => ⟨fun h => (z t h).elim,fun h => (ky t rt h).elim⟩
    have ey : sx_quiet Q e y :=
      fun t rt h => z t (((dc_af_change w ne nk ek o y).mp s t rt).mpr h)
    exact (dc_rs_line w z i).mp (rr_quiet turn.flip fe iy ey)
  obtain ⟨x,ax⟩ := d.left a
  obtain ⟨y,by'⟩ := d.left b
  obtain ⟨i,ix⟩ := turn.right x
  obtain ⟨j,jy⟩ := turn.right y
  obtain ⟨_,_,p,ei⟩ := dc_rs_active w z (shift ax ix ua)
    (fun h => na ((d.origin ax).mpr ((turn.origin ix).mp h)))
  have ij := total_aligned_flip ((p.1.2.2 ei j).mp (total_aligned_flip (shift by' jy ub)))
  exact (ir_aligned d ax by').mpr ((ir_aligned turn ix jy).mp ij)

theorem dc_af_separate (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have z := dc_ra_origin w
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    exact off (dc_af_shorten w na nu (dc_af_back w nu au) (dc_af_back w nu bu))
  intro u v h k
  obtain ⟨_,p,ou⟩ := dc_rs_move w z u
  exact detects_row detect w.1 z na nb (dc_rs_reflect w z p) ou h k

theorem dc_af_foot (w : dc_marked Q e o f M D P) (x : X) :
    ∃ v, Same Q f o v ∧ Same Q e x v := by
  have z := dc_ra_origin w
  have step := dc_ra_step w
  have q := w.2.2.2.1
  have ne := pmx_live w.1 step
  have hit := (pmx_decide w.1 step q e).resolve_right (fun quiet =>
    z e (((pmx_contact w.1 step q).2 _ _ step.2.1).mpr quiet))
  rcases pmx_decide w.1 step q x with ⟨b,rb,xb⟩|quiet
  · have nb : ¬ Origin Q b := fun h => h x (w.1 _ _ xb)
    obtain ⟨_,_,p,eb⟩ := dc_rs_active w z (rw_align rb) nb
    obtain ⟨t,rt,et⟩ := hit
    obtain ⟨v,tv⟩ := p.2.1.1 t
    have fv := (dc_rs_line w z v).mpr ((p.2.1.2.2 tv e).mp (rw_align rt))
    have vb := w.1 _ _ ((p.2.2 eb tv).mp et)
    exact ⟨v,fun r rr => ⟨fun h => (z r h).elim,fun h => (fv r rr h).elim⟩,
      (dc_af_change w ne nb (rw_align rb) x v).mp (rb_shift_meet w.1 xb vb)⟩
  exact ⟨o,fun _ _ => Iff.rfl,
    fun r rr => ⟨fun h => (quiet r rr h).elim,fun h => (z r h).elim⟩⟩

theorem dc_af_live (w : dc_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (dc_ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem dc_af_cross (w : dc_marked Q e o f M D P) : Generation.Crossing Q e f := by
  intro x y
  have z := dc_ra_origin w
  obtain ⟨_,m,oy⟩ := dc_rs_move w z y
  have p := dc_rs_reflect w z m
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨a,fa,ua⟩ := dc_af_foot w u
  obtain ⟨v,av⟩ := p.total a
  exact ⟨v,(p.compare (pmx_live w.1 (dc_ra_step w)) ux av).mp ua,
    flip ((p.compare (dc_af_live w) oy av).mp fa)⟩

theorem dc_af_partner (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  obtain ⟨a,V,d,ka,ea⟩ := dc_rs_turns w z k
  have na : ¬ Origin Q a := fun h => nk ((d.origin ka).mpr h)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun h => dc_af_live w ((d.origin lf).mp h),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨j,uj,jv⟩ := dc_af_cross w u v
    obtain ⟨i,ij⟩ := d.right j
    exact ⟨i,d.flip.same ka xu ij ((dc_af_change w ne na ea _ _).mpr uj),
      d.flip.same lf ij yv jv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (z t h).elim,fun h => (w.2.2.2.1 t rt h).elim⟩
  have az := (dc_af_change w ne na ea o f).mpr ez
  exact rr_quiet d.flip ka lf (fun t r h => z t ((az t r).mpr h))

theorem dc_ra_four (w : dc_marked Q e o f M D P) : Generation.Four Q := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  have nf := dc_af_live w
  have ef := w.2.2.2.1
  have turn := w.2.2.2.2.1
  have cross := dc_af_cross w
  obtain ⟨x,xe⟩ := (pmx_contact w.1 (dc_ra_step w) ef).1
  obtain ⟨y,yx⟩ := turn.right x
  have yf := (turn.edge yx w.2.2.2.2.2.1).mpr xe
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := dc_af_partner w nk
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (w.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := dc_af_back w nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (z t h).elim,fun h => (lk t r h).elim⟩
    exact z a (((dc_af_change w na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    dc_af_separate w ne nk (first ef kf),dc_af_separate w ne nl (last ne ke),
    dc_af_separate w nf nk (first (dc_af_back w nf ef) ke),dc_af_separate w nf nl (last nf kf)⟩

theorem dc_ag_rows (w : dc_marked Q e o f M D P)
    (xa : SameRow Q x a) (yb : SameRow Q y b) (zc : SameRow Q z c) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q a b c :=
  ir_carry_sum (dc_rows w.1) xa yb zc

theorem dc_ag_group (w : dc_marked Q e o f M D P) (sl : Generation.Slides Q)
    (ff : Generation.Four Q) : ag_laws Q o := by
  have zero := dc_ra_origin w
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho sl ff
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,t⟩ := rev.total y x
    have row := four_comm ff zero rev.toProbeSum v t
    exact ⟨y,v,(dc_ag_rows w am_refl am_refl row).mpr t⟩
  have read {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : ∃ z, T x y z ∧ SameRow Q z o := by
    obtain ⟨z,g⟩ := t.total x y
    exact ⟨z,g,Generation.intrinsic_single ho ff ⟨_,t,g⟩ v⟩
  refine ⟨zero,sl,ff,rev,fun s t => Generation.intrinsic_single ho ff s t,
    fun a b u v => four_assoc ff zero rev.toProbeSum a b u v,
    fun s t => four_comm ff zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho ff h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun t _ => eq t) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (w.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (w.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide ff zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨read t u,read t v⟩⟩

theorem dc_ag_classify (w : dc_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ k, Q x k := by
  have decide := pmx_decide w.1 (dc_ra_step w) w.2.2.2.1
  have d := w.2.2.2.2.1
  obtain ⟨a,xa⟩ := d.left x
  rcases decide x with ⟨k,_,h⟩|ex
  · exact .inr ⟨k,h⟩
  rcases decide a with ⟨b,_,h⟩|ea
  · obtain ⟨k,kb⟩ := d.right b
    exact .inr ⟨k,(d.edge xa kb).mpr h⟩
  have fx := sn_move_quiet d.flip w.2.2.2.2.2.1 xa ea
  have z := dc_ra_origin w
  have same := dc_ra_joint w x o ex fx (fun t _ => z t) (fun t _ => z t)
  exact .inl (fun t h => z t ((same t).mp h))

theorem dc_ag_linear (w : dc_marked Q e o f M D P) (p : sc_pair Q H J)
    (xa : H x a) (yb : H y b) (zc : H z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c := by
  have graph := sx_graph w.1 (dc_ra_origin w) (pmx_live w.1 (dc_ra_step w))
  have m := parallel_under graph.reverse (sc_link w.1 graph p).parallel
  obtain ⟨U,h,t⟩ := s
  let R := fun a b c => ∃ x y z, H x a ∧ H y b ∧ H z c ∧ U x y z
  refine ⟨R,⟨?_,?_,?_⟩,x,y,z,xa,yb,zc,t⟩
  · intro i j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    obtain ⟨l,uv⟩ := h.total u v
    obtain ⟨k,lk⟩ := m.total l
    exact ⟨k,u,v,l,ui,vj,lk,uv⟩
  · intro i hi j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    have pair := h.zero ((sc_origin p ui).mpr hi) v
    exact ⟨⟨u,v,v,ui,vj,vj,pair.1⟩,⟨v,u,v,vj,ui,vj,pair.2⟩⟩
  rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,r,g⟩ ⟨_,_,_,u',v',r',g'⟩
  exact (m.compare nk r r').mp
    (h.compatible nk ((m.compare nk u u').mpr dx) ((m.compare nk v v').mpr dy) g g')

theorem dc_ag_distrib (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q x y z)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o a y v) (zt : am_mul Q e o a z t) :
    IntrinsicSum Q u v t := by
  rcases xu with ⟨ao,uo⟩|⟨H,J,q,ea,xu⟩
  · have vo := dc_am_congr w yv am_zero_left ao am_refl
    have to' := dc_am_congr w zt am_zero_left ao am_refl
    obtain ⟨U,h,_⟩ := s
    exact (dc_ag_rows w uo vo to').mpr ⟨U,h,(h.zero (dc_ra_origin w) o).1⟩
  have p := dc_am_exact w q
  obtain ⟨b,yb⟩ := p.1.1 y
  obtain ⟨c,zc⟩ := p.1.1 z
  have bv := dc_am_congr w (am_of p ea yb) yv am_refl am_refl
  have ct := dc_am_congr w (am_of p ea zc) zt am_refl am_refl
  exact (dc_ag_rows w am_refl bv ct).mp (dc_ag_linear w p xu yb zc s)

theorem dc_ad_aligned (w : dc_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf := dc_af_live w
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((dc_rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (dc_rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

theorem dc_ad_spread (w : dc_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := dc_ad_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

theorem dc_ad_rigid (w : dc_marked Q e o f M D P) (z : Origin Q o)
    (total : ∀ a, ∃ b, N a b) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases dc_ad_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ex with r|⟨_,_,p,px⟩
  · intro k
    have test (nk : ¬ Origin Q k) := m nk oo xy (fun t _ => r t) k (.inl rfl)
    exact (r k).symm.trans ⟨fun h => (test (fun u => u o (w.1 _ _ h))).mp h,
      fun h => (test (fun u => u y (w.1 _ _ h))).mpr h⟩
  apply False.elim
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := total a
  rcases dc_ad_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

theorem dc_ad_agree (w : dc_marked Q e o f M D P) (g : ag_laws Q o)
    (ta : ∀ x, ∃ y, A x y) (tb : ∀ x, ∃ y, B x y)
    (fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v)
    (fb : ∀ {k x y u v}, ¬ Origin Q k → B x u → B y v → Same Q k x y → Same Q k u v)
    (ao : A o o) (bo : B o o) (ea : A e a) (eb : B e a)
    (xu : A x u) (xv : B x v) : SameRow Q u v := by
  let R := fun p q => ∃ i j r, A p i ∧ B p j ∧ IntrinsicSum Q i r j ∧ IntrinsicSum Q p r q
  have total (p : X) : ∃ q, R p q := by
    obtain ⟨i,pi⟩ := ta p
    obtain ⟨j,pj⟩ := tb p
    obtain ⟨r,ir⟩ := g.reversible.onto i j
    obtain ⟨q,pr⟩ := g.reversible.total p r
    exact ⟨q,i,j,r,pi,pj,ir,pr⟩
  have pass : ∀ {k x y u v}, ¬ Origin Q k → R x u → R y v → Same Q k x y → Same Q k u v := by
    rintro k p q s t nk ⟨i,j,r,pi,pj,ir,pr⟩ ⟨l,m,h,ql,qm,lh,qh⟩ pq
    exact g.reversible.compatible nk pq (ad_back g nk ir lh (fa nk pi ql pq) (fb nk pj qm pq)) pr qh
  have zz (p : X) := (g.reversible.zero g.origin p).2
  obtain ⟨r,ur⟩ := g.reversible.onto u v
  obtain ⟨t,xr⟩ := g.reversible.total x r
  have xt := dc_ad_rigid w g.origin total pass ⟨o,o,o,ao,bo,zz o,zz o⟩
    ⟨a,a,o,ea,eb,zz a,zz e⟩ (show R x t from ⟨u,v,r,xu,xv,ur,xr⟩)
  have eq := g.cancel (zz x) xr xt
  exact g.single ((dc_ag_rows w am_refl eq am_refl).mp (zz u)) ur

theorem dc_ad_axis (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u) :
    Aligned Q e a := by
  rcases m with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (dc_am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem dc_ad_compare (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) (xy : Same Q k x y) :
    Same Q k u v := by
  rcases m with ⟨ao,uo⟩|⟨_,_,p,ea,xu⟩
  · have vo := (dc_am_zero w n).mpr (.inl ao)
    exact fun t _ => (uo t).trans (vo t).symm
  have h := dc_am_exact w p
  obtain ⟨z,yz⟩ := h.1.1 y
  have zv := dc_am_congr w (am_of h ea yz) n am_refl am_refl
  have uz := (dc_rs_pair w (dc_ra_origin w) h).2.2 nk xu yz xy
  exact fun t rt => (uz t rt).trans (zv t)

theorem dc_ad_right (w : dc_marked Q e o f M D P) (g : ag_laws Q o)
    (s : IntrinsicSum Q a b c) (ha : am_mul Q e o a x u) (hb : am_mul Q e o b x v)
    (hc : am_mul Q e o c x t) : IntrinsicSum Q u v t := by
  have aa := dc_ad_axis w ha
  have ab := dc_ad_axis w hb
  have ac := dc_ad_axis w hc
  let A := fun p q => ∃ i j, am_mul Q e o a p i ∧ am_mul Q e o b p j ∧ IntrinsicSum Q i j q
  have ta (p : X) : ∃ q, A p q := by
    obtain ⟨i,ai,_⟩ := dc_am_total w aa p
    obtain ⟨j,bj,_⟩ := dc_am_total w ab p
    obtain ⟨q,ij⟩ := g.reversible.total i j
    exact ⟨q,i,j,ai,bj,ij⟩
  have tb (p : X) : ∃ q, am_mul Q e o c p q := by
    obtain ⟨q,m,_⟩ := dc_am_total w ac p
    exact ⟨q,m⟩
  have fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v := by
    rintro k p q i j nk ⟨d,h,ad,bh,dh⟩ ⟨l,m,al,bm,lm⟩ pq
    exact g.reversible.compatible nk (dc_ad_compare w nk ad al pq) (dc_ad_compare w nk bh bm pq) dh lm
  obtain ⟨z,uv⟩ := g.reversible.total u v
  have zt := dc_ad_agree w g ta tb fa (fun nk => dc_ad_compare w nk)
    ⟨o,o,dc_am_zero_right w aa,dc_am_zero_right w ab,(g.reversible.zero g.origin o).1⟩
    (dc_am_zero_right w ac) ⟨a,b,dc_am_one_right w aa,dc_am_one_right w ab,s⟩
    (dc_am_one_right w ac) (show A x z from ⟨u,v,ha,hb,uv⟩) hc
  exact (dc_ag_rows w am_refl am_refl zt).mp uv

theorem dc_rt_incoming (w : dc_marked Q e o f M D P) (zero : Origin Q o) (ko : M k o) :
    Aligned Q e k ∧ Q k e ∧ ∀ a, Aligned Q e a → Q a e → SameRow Q k a := by
  have s := w.2.2.2.2.2.2.1
  obtain ⟨ke,h⟩ := (s k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  exact ⟨ak,ke,fun _ aa ae => dc_touch (dc_erase w.2.2.2.2.2.2.2) ak aa ke ae⟩

theorem dc_rt_contact (w : dc_marked Q e o f M D P)
    (p : sc_pair Q A B) (ek : A e k) (ke : Q k e) :
    sc_pair Q A A ∧
    (∀ {x u v}, A x u → B x v → SameRow Q u v) ∧
    ∀ {x y z}, A x y → A y z → SameRow Q x z := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,h,ei,ik,close,_⟩ :=
    (g.2 k (p.1.aligned ek)).resolve_left (dc_excluded (dc_forget w) p ek)
  have root := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  have h2 := sc_double root
  have hit : Chain H H e k := ⟨i,ei,ik⟩
  have back := close ke
  have square {x y z} (xy : A x y) (yz : A y z) : SameRow Q x z := by
    obtain ⟨u,xu⟩ := h2.1.1 x
    obtain ⟨v,uv⟩ := h2.1.1 u
    have same := (dc_faithful (dc_forget w) h2 p hit ek (fun _ => Iff.rfl)).1
    have fixed := rw_motion_fixed w.1 (dc_axes (dc_erase g)) (dc_outside (dc_forget w)) (pmv_of (sc_double h2))
      ⟨k,hit,back⟩ (show Chain (Chain H H) (Chain H H) x v from ⟨u,xu,uv⟩)
    exact fun t => (fixed t).trans (same _ _ _ _ uv yz (same _ _ _ _ xu xy (fun _ => Iff.rfl)) t)
  obtain ⟨v,ev⟩ := p.2.1.1 e
  obtain ⟨u,ku⟩ := p.1.1 k
  have ve := w.1 _ _ ((square ek ku v).mpr ((p.2.2 ku ev).mp ke))
  have kv := dc_touch (dc_erase g) (p.1.aligned ek) (p.2.1.aligned ev) ke ve
  have agree {x y z} (xy : A x y) (xz : B x z) : SameRow Q y z :=
    (dc_faithful (dc_forget w) p (sc_swap w.1 p) ek ev kv).1 _ _ _ _ xy xz (fun _ => Iff.rfl)
  refine ⟨⟨p.1,p.1,?_⟩,@agree,@square⟩
  intro x y a b xa yb
  obtain ⟨c,yc⟩ := p.2.1.1 y
  exact (p.2.2 xa yc).trans (rw_column w.1 (agree yb yc)).symm

theorem dc_rt_return (w : dc_marked Q e o f M D P)
    (h : pmv_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e) :
    sc_pair Q (Chain H H) (Chain H H) ∧
    (∀ {x y z}, H x y → H y z → ∀ {a b}, J x a → J a b → SameRow Q z b) ∧
    ∀ {x y u v z}, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have p := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  obtain ⟨pair,agree,fixed⟩ := dc_rt_contact w (sc_double p) ⟨i,ei,ik⟩ ke
  exact ⟨pair,fun xy yz => fun xa ab => agree ⟨_,xy,yz⟩ ⟨_,xa,ab⟩,
    fun xy yu uv vz => fixed ⟨_,xy,yu⟩ ⟨_,uv,vz⟩⟩

theorem dc_rt_free (w : dc_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (xy : A x y) (nx : ¬ SameRow Q x o) (fixed : SameRow Q x y) :
    SameRow Q e k := by
  rcases ge_spread w.1 p ek with yes|spread
  · exact yes
  have ax := total_aligned_flip (rw_align (spread _ _ xy fixed))
  obtain ⟨_,_,q,ex⟩ := (dc_ra_axis w ax).resolve_left nx
  exfalso
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := p.1.1 a
  rcases ge_spread w.1 p ab with same|off
  · exact total_aligned_flip (rw_align (spread _ _ ab same))
  exact total_aligned_flip ((q.1.2.2 ex a).mpr
    (total_aligned_flip (rw_align (off _ _ xy fixed))))

theorem dc_rt_loop (w : dc_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (ke : Q k e) (xy : A x y) (nx : ¬ SameRow Q x o) :
    SameRow Q x y ↔ Q e e := by
  refine ⟨fun fixed => (dc_rt_free w p ek xy nx fixed e).mpr ke,?_⟩
  intro loop
  have row := dc_touch (dc_erase w.2.2.2.2.2.2.2) (p.1.aligned ek) (rw_align (.inl rfl)) ke loop
  exact (dc_faithful (dc_forget w) (sc_refl Q) p (rfl : e=e) ek (fun t => (row t).symm)).1
    x x x y rfl xy (fun _ => Iff.rfl)

theorem dc_rt_cycle (w : dc_marked Q e o f M D P) (ko : M k o) :
    ∃ H J i j, sc_pair Q H J ∧ H e i ∧ H i k ∧ H k j ∧ H j e ∧
      sc_pair Q (Chain H H) (Chain H H) ∧
      (∀ x y z, H x y → H y z → ¬ SameRow Q x o → (SameRow Q x z ↔ Q e e)) ∧
      (∀ x y z a b, H x y → H y z → J x a → J a b → SameRow Q z b) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have zero := dc_ra_origin w
  obtain ⟨ak,ke,_⟩ := dc_rt_incoming w zero ko
  obtain ⟨H,J,i,h,ei,ik,close,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun row => zero e ((row e).mp ke))
  have p := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  obtain ⟨j,kj,je⟩ := close ke
  obtain ⟨pair,agree,fixed⟩ := dc_rt_return w h ei ik ke
  exact ⟨H,J,i,j,p,ei,ik,kj,je,pair,fun _ y _ xy yz =>
    dc_rt_loop w pair ⟨i,ei,ik⟩ ke ⟨y,xy,yz⟩, fun _ _ _ _ _ xy yz xa ab => agree xy yz xa ab,
    fun _ _ _ _ _ xy yu uv vz => fixed xy yu uv vz⟩

theorem dc_an_group (w : dc_marked Q e o f M D P) : ag_laws Q o :=
  dc_ag_group w (dc_ra_slides w) (dc_ra_four w)

theorem dc_an_swap (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  have g := dc_an_group w
  obtain ⟨u,h⟩ := g.reversible.total y x
  exact (dc_ag_rows w am_refl am_refl (g.comm s h)).mpr h

theorem dc_an_unique (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q x y o) (t : IntrinsicSum Q x z o) : SameRow Q y z :=
  (dc_an_group w).cancel s t am_refl

theorem dc_an_axis (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Aligned Q e n ∧ ¬ SameRow Q n o := by
  have g := dc_an_group w
  have nf := dc_af_live w
  have same : Same Q f e o := fun t rt =>
    ⟨fun h => (dc_rs_back w g.origin t rt h).elim,fun h => (g.origin t h).elim⟩
  have on := g.reversible.back nf (g.reversible.zero g.origin e).2 en same
  exact ⟨(dc_rs_line w g.origin _).mp (fun t rt h => g.origin t ((on t rt).mpr h)),
    fun r => dc_am_one_live w (g.single (g.reversible.zero ((dc_am_is_zero w).mpr r) e).2 en)⟩

theorem dc_an_left (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_mul Q e o n x y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o n x b) :=
    dc_ad_right w (dc_an_group w) en am_one_left m am_zero_left
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := dc_am_total w (dc_an_axis w en).1 x
  exact dc_am_move w p am_refl am_refl (dc_an_unique w (fwd p) xy)

theorem dc_an_right (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ax : Aligned Q e x) : am_mul Q e o x n y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o x n b) :=
    dc_ag_distrib w en (dc_am_one_right w ax) m (dc_am_zero_right w ax)
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := dc_am_total w ax n
  exact dc_am_move w p am_refl am_refl (dc_an_unique w (fwd p) xy)

theorem dc_an_order_two (w : dc_marked Q e o f M D P) (m : am_mul Q e o a a e) :
    SameRow Q e a ∨ IntrinsicSum Q e a o := by
  have g := dc_an_group w
  obtain ⟨_,_,p,ea,ae⟩ := m.resolve_left (fun h => dc_am_one_live w h.2)
  have h := dc_am_exact w p
  obtain ⟨s,sum⟩ := g.reversible.total e a
  rcases dc_ag_classify w s with zero|⟨k,sk⟩
  · exact .inr ((dc_ag_rows w am_refl am_refl ((dc_am_is_zero w).mp zero)).mp sum)
  obtain ⟨v,sv⟩ := h.1.1 s
  exact .inl (dc_rt_free w h ea sv (fun r => g.origin k ((r k).mp sk))
    (g.comm sum (dc_ag_linear w h ea ae sv sum)))

theorem dc_an_contact (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Q e e ∨ Q n e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  obtain ⟨_,ke,_⟩ := dc_rt_incoming w (dc_ra_origin w) ko
  obtain ⟨H,J,i,j,h,ei,ik,kj,je,both,_⟩ := dc_rt_cycle w ko
  rcases dc_an_order_two w (am_of both ⟨i,ei,ik⟩ ⟨j,kj,je⟩) with r|t
  · exact .inl ((r e).mpr ke)
  exact .inr ((dc_an_unique w en t e).mpr ke)

theorem dc_an_bridge (w : dc_marked Q e o f M D P) (d : Bridge Q Q G)
    (xy : IntrinsicSum Q x y o) (xa : G x a) (yb : G y b) : IntrinsicSum Q a b o := by
  obtain ⟨c,oc⟩ := d.left o
  have co := (dc_am_is_zero w).mp ((d.origin oc).mp (dc_ra_origin w))
  exact (dc_ag_rows w am_refl am_refl co).mp ((ir_carry_sum d xa yb oc).mp xy)

theorem dc_an_sum_axis (w : dc_marked Q e o f M D P) (ai : Aligned Q e i) (aj : Aligned Q e j)
    (s : IntrinsicSum Q i j a) : Aligned Q e a := by
  have g := dc_an_group w
  have low {b} (ab : Aligned Q e b) : Same Q f b o := fun t rt =>
    ⟨fun h => ((dc_rs_line w g.origin _).mpr ab t rt h).elim,fun h => (g.origin t h).elim⟩
  have ao := g.reversible.compatible (dc_af_live w) (low ai) (low aj) s (g.reversible.zero g.origin o).1
  exact (dc_rs_line w g.origin _).mp (fun t rt h => g.origin t ((ao t rt).mp h))

theorem dc_ar_sym (w : dc_marked Q e o f M D P) : Q x y ↔ Q y x :=
  ⟨w.1 _ _,w.1 _ _⟩

theorem dc_ar_roll (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) (xe : Q x e) : Q y e := by
  have ra := dc_ad_axis w ab
  have rb := dc_ad_axis w ba
  have rx := dc_am_closed w ab rb
  have na : ¬ SameRow Q a o := fun z =>
    (dc_am_is_zero w).mpr ((dc_am_zero w ab).mpr (.inl z)) _ xe
  obtain ⟨v,aa,_⟩ := dc_am_total w ra y
  have xa := dc_am_compose w ab ba aa
  have ax : am_mul Q e o a x v := by
    obtain ⟨n,en,_⟩ := (dc_an_group w).inverse e
    rcases dc_an_contact w en with ee|ne
    · have ex := dc_touch (dc_erase w.2.2.2.2.2.2.2) am_unit rx ee xe
      have av := dc_am_congr w am_one_left xa ex am_refl
      exact dc_am_move w (dc_am_one_right w ra) am_refl ex av
    have nx := dc_touch (dc_erase w.2.2.2.2.2.2.2) (dc_an_axis w en).1 rx ne xe
    have nv := dc_am_move w xa (am_rev nx) am_refl am_refl
    exact dc_am_move w ((dc_an_right w en ra).mpr ((dc_an_left w en).mp nv)) am_refl nx am_refl
  exact ((dc_am_cancel w na aa ax).mpr am_refl e).mpr xe

theorem dc_ar_rotate (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) : Q x e ↔ Q y e :=
  ⟨dc_ar_roll w ab ba,dc_ar_roll w ba ab⟩

theorem dc_ar_right (w : dc_marked Q e o f M D P)
    (sa : am_star Q e o a b) (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    Q u y ↔ Q x v := by
  have ry := dc_ad_axis w yb
  obtain ⟨h,rh,sh,_⟩ := dc_am_star_total w ry
  obtain ⟨i,hu,_⟩ := dc_am_total w rh u
  obtain ⟨j,hx,_⟩ := dc_am_total w rh x
  obtain ⟨k,aj,_⟩ := dc_am_total w (dc_am_star_axis w sa) j
  obtain ⟨l,ah,_⟩ := dc_am_total w (dc_am_star_axis w sa) h
  have vx := dc_am_anti w sh (dc_am_star_rev w sa) yb ah
  obtain ⟨r,lx,_⟩ := dc_am_total w (dc_am_star_axis w (dc_am_star_rev w vx)) x
  have e1 := dc_am_compose w hx xa hu
  have e2 := dc_am_compose w ah hx aj
  have equal := dc_am_congr w e2 lx am_refl am_refl
  exact ((dc_am_character w rh).mp (dc_am_star_rev w sh) u i hu).symm.trans
    ((dc_ar_rotate w e1 aj).trans ((equal e).trans
      ((dc_am_character w (dc_am_star_axis w (dc_am_star_rev w vx))).mp (dc_am_star_rev w vx) x r lx)))

end

/-! ## InterVertical -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k x y z w t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p r s n g : X}

/-- Every scalar action preserves the line through the transverse mark. -/
theorem dc_av_aligned (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Aligned Q f x := by
  rcases af with ⟨_,xo⟩|⟨_,_,p,_,fx⟩
  · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev xo)
  exact p.1.aligned fx

/-- Scalar coordinates on the transverse line are unique. The difference
    of two coordinates acts as zero on f only if it is itself zero. -/
theorem dc_av_unique (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) :
    SameRow Q x y ↔ SameRow Q a b := by
  refine ⟨fun xy => ?_,fun ab => dc_am_congr w af bf ab am_refl⟩
  have g := dc_an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨d,bd,db⟩ := g.inverse b
  obtain ⟨j,yj,_⟩ := g.inverse y
  have nb := (dc_an_left w en).mpr bd
  have df := dc_am_compose w nb bf ((dc_an_left w en).mpr yj)
  obtain ⟨r,dr⟩ := g.reversible.total d a
  have rr := dc_an_sum_axis w (dc_ad_axis w df) (dc_ad_axis w af) dr
  obtain ⟨s,rs,_⟩ := dc_am_total w rr f
  have jx := dc_ad_right w g dr df af rs
  have jo := (dc_ag_rows w am_refl xy am_refl).mp jx
  have so := g.single jo (dc_an_swap w yj)
  have ro := ((dc_am_zero w rs).mp so).resolve_right
    (fun fo => dc_af_live w ((dc_am_is_zero w).mpr fo))
  exact g.cancel dr db ro

/-- The transverse mark admits a contact at the same sign as the unit.
    A contact symmetry respects negation even when it changes scalars. -/
theorem dc_av_anchor (w : dc_marked Q e o f M D P) :
    ∃ k z, am_mul Q e o k f z ∧ Q k e ∧ Q z f := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨n,en,_⟩ := (dc_an_group w).inverse e
  rcases dc_an_contact w en with ee|ne
  · exact ⟨e,f,am_one_left,ee,(d.edge fe fe).mpr ee⟩
  obtain ⟨z,zn⟩ := d.right n
  exact ⟨n,z,(dc_an_left w en).mpr (dc_an_bridge w d.flip en fe zn),
    ne,(d.edge zn fe).mpr ne⟩

/-- On either line a contact with its mark determines a single row. -/
theorem dc_av_unit (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Q x f ↔ Q a e := by
  obtain ⟨k,z,kf,ke,zf⟩ := dc_av_anchor w
  have same := dc_av_unique w af kf
  rcases af with ⟨ao,xo⟩|⟨_,_,p,ea,fx⟩
  · exact ⟨fun xf => (dc_ra_origin w f ((xo f).mp xf)).elim,
      fun ae => (dc_ra_origin w e ((ao e).mp ae)).elim⟩
  have zx := (p.1.2.2 fx z).mp (total_aligned_flip (dc_av_aligned w kf))
  have ka := (p.1.2.2 ea k).mp (total_aligned_flip (dc_ad_axis w kf))
  exact ⟨fun xf => (same.mp (am_rev (ge_touch zx zf xf)) e).mpr ke,
    fun ae => (same.mpr (am_rev (ge_touch ka ke ae)) f).mpr zf⟩

/-- Move one factor across the contact using its adjoint. The remaining
    factor can be tested at either mark with the preceding unit test. -/
theorem dc_av_contact (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) : Q x y ↔ Q a b := by
  have rb := dc_ad_axis w bf
  obtain ⟨t,rt,_,tb,_⟩ := dc_am_star_total w rb
  obtain ⟨r,tr,_⟩ := dc_am_total w rt a
  obtain ⟨s,ts,_⟩ := dc_am_total w rt x
  exact (dc_am_adjoint w tb ts bf).symm.trans
    ((dc_av_unit w (dc_am_compose w tr af ts)).trans
      (dc_am_adjoint w tb tr (dc_am_one_right w rb)))

/-- Coverage follows from the paired orbit on the line through f.
    There is no requirement that D send a coordinate to its scalar. -/
theorem dc_av_cover (w : dc_marked Q e o f M D P) (fx : Aligned Q f x) :
    ∃ b, am_mul Q e o b f x := by
  rcases dc_ag_classify w x with ox|⟨k,xk⟩
  · exact ⟨o,.inl ⟨am_refl,(dc_am_is_zero w).mp ox⟩⟩
  obtain ⟨_,_,h,xf⟩ := dc_af_orbit w (dc_af_live w) (fun h => h k xk) fx
  obtain ⟨b,eb⟩ := h.1.1 e
  exact ⟨b,am_of h eb xf⟩

theorem dc_av_read (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) : Same Q e z a ∧ Same Q f z x := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  have ex := (dc_rsl_reverse_line w x).mpr (dc_av_aligned w af)
  have fa := (dc_rs_line w g.origin a).mpr ra
  have exo : Same Q e x o := fun t rt =>
    ⟨fun h => (ex t rt h).elim,fun h => (g.origin t h).elim⟩
  have fao : Same Q f a o := fun t rt =>
    ⟨fun h => (fa t rt h).elim,fun h => (g.origin t h).elim⟩
  exact ⟨g.reversible.compatible (pmx_live w.1 (dc_ra_step w)) (fun _ _ => Iff.rfl)
    exo s (g.reversible.zero g.origin a).2,
    g.reversible.compatible (dc_af_live w) fao (fun _ _ => Iff.rfl) s
      (g.reversible.zero g.origin x).1⟩

theorem dc_av_test (w : dc_marked Q e o f M D P) (s : Same Q k x y)
    (r : Aligned Q k t) : Q x t ↔ Q y t := by
  obtain ⟨a,ra,row⟩ := r
  exact (rw_column w.1 row).symm.trans ((s a ra).trans (rw_column w.1 row))

theorem dc_av_project (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (rt : Aligned Q e t) :
    Q z t ↔ Q a t :=
  dc_av_test w (dc_av_read w s af ra).1 rt

theorem dc_av_second (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (tf : am_mul Q e o t f y) :
    Q z y ↔ Q b t :=
  (dc_av_test w (dc_av_read w s af ra).2 (dc_av_aligned w tf)).trans (dc_av_contact w af tf)

/-- Every row decomposes as a horizontal scalar plus a vertical scalar
    acting on the transverse mark. -/
theorem dc_av_coordinates (w : dc_marked Q e o f M D P) (z : X) :
    ∃ a b x, Aligned Q e a ∧ Aligned Q e b ∧ am_mul Q e o b f x ∧ IntrinsicSum Q a x z := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  obtain ⟨a,fa,ea⟩ := dc_af_foot w z
  have ra := (dc_rs_line w g.origin a).mp (fun t rt h => g.origin t ((fa t rt).mpr h))
  obtain ⟨x,s⟩ := g.reversible.onto a z
  have exo := g.reversible.back (pmx_live w.1 (dc_ra_step w)) s (g.reversible.zero g.origin a).2 ea
  have fx := (dc_rsl_reverse_line w x).mp (fun t rt h => g.origin t ((exo t rt).mp h))
  obtain ⟨b,bf⟩ := dc_av_cover w fx
  exact ⟨a,b,x,ra,dc_ad_axis w bf,bf,s⟩

theorem dc_av_separate (w : dc_marked Q e o f M D P) : Generation.Separates Q e f := by
  apply dc_af_separate w (pmx_live w.1 (dc_ra_step w)) (dc_af_live w)
  intro ef
  have ff := (dc_rs_line w (dc_ra_origin w) f).mpr ef
  have fe := w.2.2.2.2.2.1
  have ee := rr_quiet w.2.2.2.2.1 fe fe ff
  exact dc_ra_origin w e (((pmx_contact w.1 (dc_ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

end

/-! ## InterFormula -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {p q r s g : X}

theorem dc_ap_sep (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (s : Same Q e a b) : SameRow Q a b := by
  have qa := (dc_rs_line w (dc_ra_origin w) _).mpr ra
  have qb := (dc_rs_line w (dc_ra_origin w) _).mpr rb
  exact dc_av_separate w s (fun t r => ⟨fun h => (qa t r h).elim,fun h => (qb t r h).elim⟩)

theorem dc_ap_unique (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (k : ap_value Q e o x y b) : SameRow Q a b := by
  apply dc_ap_sep w h.1 k.1
  intro t rt
  obtain ⟨_,p,_⟩ := dc_am_total w (rw_align rt) y
  exact (h.2 p).symm.trans (k.2 p)

theorem dc_ap_compat (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (ab : SameRow Q a b) :
    ap_value Q e o u v b := by
  refine ⟨am_along h.1 ab,?_⟩
  intro t s ts
  exact (xu s).symm.trans ((h.2 (dc_am_move w ts am_refl (am_rev yv) am_refl)).trans (ab t))

theorem dc_ap_zero (w : dc_marked Q e o f M D P) (x : X) : ap_value Q e o o x o :=
  ⟨dc_am_null w,fun {_ _} _ => ⟨fun h => (dc_ra_origin w _ h).elim,fun h => (dc_ra_origin w _ h).elim⟩⟩

theorem dc_ap_null (w : dc_marked Q e o f M D P) (oy : Origin Q y) (x : X) :
    ap_value Q e o x y o := by
  refine ⟨dc_am_null w,?_⟩
  intro t u m
  have z := (dc_am_is_zero w).mpr ((dc_am_zero w m).mpr (.inr ((dc_am_is_zero w).mp oy)))
  exact ⟨fun h => (z x (w.1 _ _ h)).elim,fun h => (dc_ra_origin w _ h).elim⟩

theorem dc_ap_equal (w : dc_marked Q e o f M D P) (ny : ¬ Origin Q y)
    (h : ap_value Q e o x y a) (k : ap_value Q e o z y a) : Same Q y x z := by
  intro t rt
  rcases dc_ag_classify w t with zo|⟨u,tu⟩
  · exact ⟨fun v => (zo _ (w.1 _ _ v)).elim,fun v => (zo _ (w.1 _ _ v)).elim⟩
  obtain ⟨H,J,p,yt⟩ := dc_af_orbit w ny (fun o => o _ tu) (rw_align rt)
  obtain ⟨b,eb⟩ := p.1.1 e
  have m : am_mul Q e o b y t := am_of p eb yt
  exact (h.2 m).trans (k.2 m).symm

theorem dc_ap_change (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (s : Same Q y z x) : ap_value Q e o z y a := by
  refine ⟨h.1,?_⟩
  intro t u m
  have ru : Aligned Q y u := by
    rcases m with ⟨_,uo⟩|⟨_,_,p,_,yu⟩
    · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev uo)
    exact p.1.aligned yu
  exact (dc_av_test w s ru).trans (h.2 m)

theorem dc_ap_linear (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (bx : am_mul Q e o b x z) (ba : am_mul Q e o b a c) : ap_value Q e o z y c := by
  refine ⟨dc_am_closed w ba h.1,?_⟩
  intro t u ty
  obtain ⟨d,rd,bd,_⟩ := dc_am_star_total w (dc_ad_axis w ba)
  obtain ⟨r,du,_⟩ := dc_am_total w rd u
  obtain ⟨s,dt,_⟩ := dc_am_total w rd t
  exact (dc_am_adjoint w bd bx du).trans
    ((h.2 (dc_am_compose w dt ty du)).trans (dc_am_adjoint w bd ba dt).symm)

theorem dc_ap_divide (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (na : ¬ SameRow Q a o) : ∃ t, am_mul Q e o t a b := by
  obtain ⟨i,_,_,_,_,ia,_⟩ := dc_am_inverse w ra na
  obtain ⟨t,bi,_⟩ := dc_am_total w rb i
  exact ⟨t,dc_am_compose w bi ia (dc_am_one_right w rb)⟩

theorem dc_ap_add (w : dc_marked Q e o f M D P) (h : ap_value Q e o x t a)
    (k : ap_value Q e o y t b) (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) :
    ap_value Q e o z t c := by
  have g := dc_an_group w
  have zero := g.reversible.zero g.origin
  rcases dc_ag_classify w t with ot|⟨r,tr⟩
  · have ao := dc_ap_unique w h (dc_ap_null w ot x)
    have bo := dc_ap_unique w k (dc_ap_null w ot y)
    have oc := g.single (zero o).1 ((dc_ag_rows w ao bo am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_null w ot z) am_refl am_refl oc
  have nt : ¬ Origin Q t := fun q => q _ tr
  have same {u v} (p : IntrinsicSum Q x u v) (tu : Same Q t y u) : Same Q t z v :=
    g.reversible.compatible nt (fun _ _ => Iff.rfl) tu xy p
  rcases dc_ag_classify w a with oa|⟨r,ar⟩
  · have ao := (dc_am_is_zero w).mp oa
    have xo := dc_ap_equal w nt (dc_ap_compat w h am_refl am_refl ao) (dc_ap_zero w t)
    have zy := g.reversible.compatible nt xo (fun _ _ => Iff.rfl) xy (zero y).1
    have bc := g.single (zero b).1 ((dc_ag_rows w ao am_refl am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_change w k zy) am_refl am_refl bc
  obtain ⟨i,ia⟩ := dc_ap_divide w h.1 k.1 (fun ao => (dc_am_is_zero w).mpr ao _ ar)
  have ri := dc_ad_axis w ia
  obtain ⟨u,ix,_⟩ := dc_am_total w ri x
  have yu := dc_ap_equal w nt k (dc_ap_linear w h ix ia)
  obtain ⟨j,ej⟩ := g.reversible.total e i
  have rj := dc_an_sum_axis w am_unit ri ej
  obtain ⟨v,jx,_⟩ := dc_am_total w rj x
  obtain ⟨d,ja,_⟩ := dc_am_total w rj a
  have xv := dc_ad_right w g ej am_one_left ix jx
  have ad := dc_ad_right w g ej am_one_left ia ja
  exact dc_ap_compat w (dc_ap_change w (dc_ap_linear w h jx ja) (same xv yu))
    am_refl am_refl (g.single ad ab)

theorem dc_ap_swap (w : dc_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : am_star Q e o a b) : ap_value Q e o y x b := by
  have rb := dc_am_star_axis w (dc_am_star_rev w s)
  refine ⟨rb,?_⟩
  intro t u tx
  obtain ⟨i,ri,ti,_⟩ := dc_am_star_total w (dc_ad_axis w tx)
  obtain ⟨v,iy,_⟩ := dc_am_total w ri y
  obtain ⟨k,at',_⟩ := dc_am_total w h.1 t
  have eq : Q k e ↔ Q a i := dc_ar_right w ti at' (am_one_left (e := e))
  exact (dc_ar_sym w).trans ((dc_am_adjoint w ti tx iy).trans
    ((h.2 iy).trans (eq.symm.trans (((dc_am_character w h.1).mp s t k at').trans (dc_ar_sym w)))))

theorem dc_ap_coordinates (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a) :
    ap_value Q e o z e a ∧ ap_value Q e o z f b := by
  refine ⟨⟨ra,?_⟩,⟨dc_ad_axis w bf,fun m => dc_av_second w s bf ra m⟩⟩
  intro t u te
  have rt := dc_ad_axis w te
  have ut := dc_am_congr w te (dc_am_one_right w rt) am_refl am_refl
  exact (rw_column w.1 ut).trans (dc_av_project w s bf ra rt)

theorem dc_ap_formula (w : dc_marked Q e o f M D P)
    (g : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x)
    (h : IntrinsicSum Q c y t) (df : am_mul Q e o d f y)
    (ci : am_star Q e o c i) (dj : am_star Q e o d j)
    (ai : am_mul Q e o a i u) (bj : am_mul Q e o b j v)
    (uv : IntrinsicSum Q u v k) : ap_value Q e o z t k := by
  have co := dc_ap_coordinates w h df (dc_am_star_axis w ci)
  exact dc_ap_add w
    (dc_ap_linear w (dc_ap_swap w co.1 ci) (dc_am_one_right w (dc_ad_axis w ai)) ai)
    (dc_ap_linear w (dc_ap_swap w co.2 dj) bf bj) g uv

end

/-! ## InterSwap -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {p q r s g : X}

/-- Interchange the coefficients of e and f. No choice of names for
    the coordinates or their images is required. -/
def ixc_swap (Q : X → X → Prop) (e o f x y : X) :=
  ∃ a b u v, am_mul Q e o a f u ∧ am_mul Q e o b f v ∧
    IntrinsicSum Q a v x ∧ IntrinsicSum Q b u y

theorem ixc_rev (s : ixc_swap Q e o f x y) : ixc_swap Q e o f y x := by
  obtain ⟨a,b,u,v,af,bf,h,k⟩ := s
  exact ⟨b,a,v,u,bf,af,k,h⟩

theorem ixc_total (w : dc_marked Q e o f M D P) (x : X) :
    ∃ y, ixc_swap Q e o f x y := by
  obtain ⟨a,b,v,ra,_,bf,s⟩ := dc_av_coordinates w x
  obtain ⟨u,af,_⟩ := dc_am_total w ra f
  obtain ⟨y,t⟩ := (dc_an_group w).reversible.total b u
  exact ⟨y,a,b,u,v,af,bf,s,t⟩

/-- Swapping both arguments reverses the order of the two summands
    in the comparison. No commutativity of multiplication is used. -/
theorem ixc_compare (w : dc_marked Q e o f M D P)
    (s : ixc_swap Q e o f x y) (t : ixc_swap Q e o f z r) :
    ∃ k, ap_value Q e o x z k ∧ ap_value Q e o y r k := by
  obtain ⟨a,b,u,v,af,bf,ax,by'⟩ := s
  obtain ⟨c,d,g,h,cf,df,cz,dr⟩ := t
  obtain ⟨i,_,ci,_⟩ := dc_am_star_total w (dc_ad_axis w cf)
  obtain ⟨j,_,dj,_⟩ := dc_am_star_total w (dc_ad_axis w df)
  obtain ⟨p,ai,_⟩ := dc_am_total w (dc_ad_axis w af) i
  obtain ⟨q,bj,_⟩ := dc_am_total w (dc_ad_axis w bf) j
  obtain ⟨k,pq⟩ := (dc_an_group w).reversible.total p q
  exact ⟨k,dc_ap_formula w ax bf cz df ci dj ai bj pq,
    dc_ap_formula w by' af dr cf dj ci bj ai (dc_an_swap w pq)⟩

theorem ixc_bridge (w : dc_marked Q e o f M D P) : Bridge Q Q (ixc_swap Q e o f) := by
  refine ⟨ixc_total w,fun x => ?_,?_⟩
  · obtain ⟨y,h⟩ := ixc_total w x
    exact ⟨y,ixc_rev h⟩
  intro x y u v xu yv
  obtain ⟨_,p,q⟩ := ixc_compare w xu yv
  exact (ap_contact p).trans (ap_contact q).symm

theorem ixc_axis (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    ixc_swap Q e o f a x := by
  have g := dc_an_group w
  exact ⟨a,o,x,o,af,am_zero_left,(g.reversible.zero g.origin a).2,
    (g.reversible.zero g.origin x).1⟩

/-- Each paired motion acts on the two recovered coordinates in the
    same way. In particular the square commutes on all rows. -/
theorem ixc_commute (w : dc_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : ixc_swap Q e o f x y) (xz : H x z) (yt : H y t) :
    ixc_swap Q e o f z t := by
  obtain ⟨a,b,u,v,af,bf,s,r⟩ := xy
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨c,ac⟩ := p.1.1 a
  obtain ⟨d,bd⟩ := p.1.1 b
  obtain ⟨g,ug⟩ := p.1.1 u
  obtain ⟨h,vh⟩ := p.1.1 v
  exact ⟨c,d,g,h,dc_am_compose w (am_of p ei ac) af (am_of p ei ug),
    dc_am_compose w (am_of p ei bd) bf (am_of p ei vh),
    dc_ag_linear w p ac vh xz s,dc_ag_linear w p bd ug yt r⟩

/-- One interchange supplies all required squares at once. -/
theorem ixc_restore (w : dc_marked Q e o f M D P) :
    rw_marked Q e o f M (ixc_swap Q e o f) P := by
  have ef := ixc_axis w (am_one_left (x := f))
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,ixc_bridge w,ixc_rev ef,w.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.1,?_⟩
  intro a ra
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,i,p,ei,ia,close,path⟩
  · exact .inl ao
  have q := dc_am_exact w p
  obtain ⟨v,fv⟩ := q.1.1 f
  exact .inr ⟨H,J,i,f,v,p,ei,ia,ef,ixc_commute w q ef ei fv,fv,close,path⟩

end

/-! ## InterSelect -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o h w : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {r s : X}
open Concise.ContactInput

/-- The two recovery steps precede any introduction of coordinates. -/
theorem ixc_frame (h : transverse Q) :
    ∃ e o f M D P, dc_marked Q e o f M D P := by
  obtain ⟨_,_,_,_,_,w⟩ := ixc_literal.mp h
  obtain ⟨_,_,s⟩ := il_turn w
  obtain ⟨_,_,_,_,r⟩ := dc_normalize s
  exact ⟨_,_,_,_,_,_,r⟩

theorem ixc_rows (h : transverse Q) : rows Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame h
  exact rw_literal.mpr ⟨_,_,_,_,_,_,ixc_restore w⟩

theorem ixc_iff : transverse Q ↔ rows Q :=
  ⟨ixc_rows, fun h => ixc_weaken (un_weaken h)⟩

end

/-! ## CoordLiteral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j l x z w u v t : X}
variable {M : X → X → Prop}
variable {H J V : X → X → Prop}
variable {p q r s n : X}
open Concise.ContactInput

theorem ce_literal : edgeReturn Q ↔ ∃ e o f M p, ce_raw Q e o f M p := by
  constructor
  · rintro ⟨e,o,f,M,p,sym,⟨ml,mr,shift⟩,oe,q,nf,split,grid⟩
    refine ⟨e,o,f,M,p,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      nf,?_,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,⟨h,j,q⟩,ez,za,b,c,d,i,V,W,⟨v,w,t⟩,s⟩
    · exact .inl row
    exact .inr ⟨H,J,z,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,q⟩,ez,za,b,c,d,i,V,W,
      ⟨rw_pair_literal.mp v,rw_pair_literal.mp w,t⟩,s⟩
  rintro ⟨e,o,f,M,p,sym,⟨ml,mr,shift⟩,oe,q,nf,split,grid⟩
  refine ⟨e,o,f,M,p,sym,⟨ml,mr,?_⟩,oe,?_,nf,?_,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,⟨h,j,q⟩,ez,za,b,c,d,i,V,W,⟨v,w,t⟩,s⟩
  · exact .inl row
  exact .inr ⟨H,J,z,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,q⟩,ez,za,b,c,d,i,V,W,
    ⟨rw_pair_literal.mpr v,rw_pair_literal.mpr w,t⟩,s⟩

theorem ce_previous : edgeReturn Q ↔ transverse Q := by
  apply Iff.trans ce_literal
  apply Iff.trans _ ixc_literal.symm
  constructor
  · rintro ⟨e,o,f,M,h⟩
    exact ⟨e,o,f,M,ce_iff.mp h⟩
  rintro ⟨e,o,f,M,h⟩
  exact ⟨e,o,f,M,ce_iff.mpr h⟩

theorem ce_rows : edgeReturn Q ↔ rows Q := ce_previous.trans ixc_iff

end

/-! ## ReturnOrderBall -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a x : X}

/-- Strict unit ball for the recovered Hermitian form. -/
def rball (Q : X → X → Prop) (e o x : X) :=
  ∃ a, ap_value Q e o x x a ∧ ro_less Q e o a e

end

/-! ## ReturnOrderCount -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop} {S : X → Prop}

/-- The least domain of rows containing zero and closed under adding
    the unit. It includes every representative of the zero row. -/
def rc_count (Q : X → X → Prop) (e o x : X) :=
  ∀ S : X → Prop, (∀ a, SameRow Q a o → S a) →
    (∀ a b, S a → IntrinsicSum Q a e b → S b) → S x

theorem rc_null (r : SameRow Q a o) : rc_count Q e o a :=
  fun _ zero _ => zero a r

theorem rc_succ (h : rc_count Q e o a) (s : IntrinsicSum Q a e b) :
    rc_count Q e o b := fun S zero step => step a b (h S zero step) s

/-- The step can use membership of its input as well as the induction
    hypothesis. Nothing is required of the predicate outside the domain. -/
theorem rc_induct (h : rc_count Q e o x) (S : X → Prop)
    (zero : ∀ a, SameRow Q a o → S a)
    (step : ∀ a b, rc_count Q e o a → S a → IntrinsicSum Q a e b → S b) : S x :=
  (h (fun a => rc_count Q e o a ∧ S a)
    (fun a r => ⟨rc_null r,zero a r⟩)
    (fun a b p s => ⟨rc_succ p.1 s,step a b p.1 p.2 s⟩)).2

theorem rc_cases (h : rc_count Q e o a) :
    SameRow Q a o ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x e a :=
  rc_induct h (fun b => SameRow Q b o ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x e b)
    (fun _ r => .inl r) (fun x _ hx _ s => .inr ⟨x,hx,s⟩)

theorem rc_self (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    am_star Q e o a a :=
  h (fun x => am_star Q e o x x)
    (fun _ r => am_star_move w am_star_zero (am_rev r) (am_rev r))
    (fun _ _ p s => ap_star_add w p am_star_one s s)

theorem rc_injective (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a e x) (t : IntrinsicSum Q b e y) (row : SameRow Q x y) :
    SameRow Q a b := (an_group w).cancel (an_swap w s) (an_swap w t) row

/-- The recursion equation x + (a + 1) = (x + a) + 1 holds on names. -/
theorem rc_add_step (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a e b) (p : IntrinsicSum Q x a y) :
    IntrinsicSum Q x b z ↔ IntrinsicSum Q y e z := by
  refine ⟨?_,az_rotate w p s⟩
  intro t
  have g := an_group w
  obtain ⟨u,r⟩ := g.reversible.total y e
  exact (ag_rows w am_refl am_refl (g.assoc p s r t)).mp r

theorem rc_add_zero (w : rw_marked Q e o f M D P) (r : SameRow Q a o) :
    IntrinsicSum Q x a y ↔ SameRow Q x y := by
  have g := an_group w
  have s := (ag_rows w am_refl r am_refl).mpr (g.reversible.zero g.origin x).2
  exact ⟨fun t => g.single s t,fun xy => (ag_rows w am_refl am_refl xy).mp s⟩

/-- Two generated rows differ by a generated increment in one
    direction. This comparison uses induction and addition alone. -/
theorem rc_distance (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) :
    ∃ d, rc_count Q e o d ∧ (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) := by
  have g := an_group w
  have lift {x y a b d} (s : IntrinsicSum Q x e a) (t : IntrinsicSum Q y e b)
      (h : IntrinsicSum Q x d y) : IntrinsicSum Q a d b :=
    an_swap w ((rc_add_step w s (an_swap w h)).mpr t)
  refine rc_induct hx (fun a => ∀ b, rc_count Q e o b →
    ∃ d, rc_count Q e o d ∧ (IntrinsicSum Q a d b ∨ IntrinsicSum Q b d a)) ?_ ?_ y hy
  · intro a ao b hb
    exact ⟨b,hb,.inl ((ag_rows w ao am_refl am_refl).mpr (g.reversible.zero g.origin b).1)⟩
  intro a b ha ih s u hu
  rcases rc_cases hu with uo|⟨v,hv,t⟩
  · exact ⟨b,rc_succ ha s,.inr ((ag_rows w uo am_refl am_refl).mpr
      (g.reversible.zero g.origin b).1)⟩
  obtain ⟨d,hd,p⟩ := ih v hv
  exact ⟨d,hd,p.imp (lift s t) (lift t s)⟩

end

/-! ## ReturnOrderParts -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h m x y w t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- Multiplication by the sum of the mark with itself is doubling
    on every row, with no restriction on the input. -/
theorem ri_double (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e a) :
    am_mul Q e o a x y ↔ IntrinsicSum Q x x y := by
  have fwd {t} (m : am_mul Q e o a x t) :=
    ad_right w (an_group w) ee am_one_left am_one_left m
  refine ⟨fwd,?_⟩
  intro h
  obtain ⟨t,m,_⟩ := am_total w (an_sum_axis w am_unit am_unit ee) x
  exact am_move w m am_refl am_refl ((an_group w).single (fwd m) h)

end

/-! ## ReturnOrderRoots -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k m x y w u t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}

/-- The grid reaches each nonzero axial row by two steps of one
    motion. Its intermediate point is a square root in the row arithmetic. -/
theorem rr_root (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_mul Q e o b b a := by
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,b,_,_,p,eb,ba,_⟩
  · exact ⟨o,am_null w,.inl ⟨am_refl,ao⟩⟩
  exact ⟨b,p.1.aligned eb,am_of (am_exact w p) eb ba⟩

/-- Multiplying the squares or squaring the product gives the same row.
    The final multiplication may use the original output representative. -/
theorem rr_square_product (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (uu : am_mul Q e o u u b)
    (tu : am_mul Q e o t u d) (ab : am_mul Q e o a b c) :
    am_mul Q e o d d c := by
  have rt := ad_axis w tt
  obtain ⟨x,tb,_⟩ := am_total w rt b
  obtain ⟨y,tx,_⟩ := am_total w rt x
  have ud := az_exchange w tu (ah_reverse w (ad_axis w uu) tu) uu tu tb
  have cy := am_assoc w tt tb ab tx
  exact am_compose w tu ud (am_move w tx am_refl am_refl (am_rev cy))

theorem rr_square_star (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (tu : am_star Q e o t u) (ab : am_star Q e o a b) :
    am_mul Q e o u u b := by
  obtain ⟨x,uu,_⟩ := am_total w (am_star_axis w (am_star_rev w tu)) u
  exact am_move w uu am_refl am_refl (am_star_congr w (am_anti w tu tu tt uu) ab am_refl)

/-- If t² = a, the product of t and its adjoint is fixed and squares
    to the product of a and its adjoint. -/
theorem rr_norm (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (m : am_mul Q e o a b c) : ro_real_square Q e o c := by
  obtain ⟨t,rt,tt⟩ := rr_root w (am_star_axis w ab)
  obtain ⟨u,_,tu,ut,_⟩ := am_star_total w rt
  obtain ⟨d,p,_⟩ := am_total w rt u
  exact ⟨d,am_anti w tu ut p p,rr_square_product w tt (rr_square_star w tt tu ab) p m⟩

/-- Two roots of the same square are opposite or have identical rows.
    When the sum is nonzero, multiplication by it cancels. -/
theorem rr_square_split (w : rw_marked Q e o f M D P)
    (tt : am_mul Q e o t t a) (uu : am_mul Q e o u u a) :
    SameRow Q t u ∨ IntrinsicSum Q t u o := by
  have rt := ad_axis w tt
  have ru := ad_axis w uu
  have g := an_group w
  obtain ⟨x,s⟩ := g.reversible.total t u
  rcases ag_classify w x with h|⟨k,h⟩
  · exact .inr ((ag_rows w am_refl am_refl ((am_is_zero w).mp h)).mp s)
  have rx := an_sum_axis w rt ru s
  obtain ⟨b,tu,_⟩ := am_total w rt u
  obtain ⟨c,xt,_⟩ := am_total w rx t
  obtain ⟨d,xu,_⟩ := am_total w rx u
  have ac := ad_right w g s tt (ah_reverse w ru tu) xt
  have bd := ad_right w g s tu uu xu
  exact .inl ((am_cancel w (fun r => g.origin k ((r k).mp h)) xt xu).mpr (g.comm ac bd))

/-- The adjoint of a root of a fixed scalar is either the same root
    or its negative. Its norm is therefore the scalar or its negative. -/
theorem rr_sign (w : rw_marked Q e o f M D P) (sa : am_star Q e o a a) :
    ro_real_square Q e o a ∨ ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q a d o := by
  obtain ⟨t,rt,tt⟩ := rr_root w (am_star_axis w sa)
  obtain ⟨u,_,tu,_⟩ := am_star_total w rt
  rcases rr_square_split w tt (rr_square_star w tt tu sa) with row|neg
  · exact .inl ⟨t,am_star_move w tu am_refl (am_rev row),tt⟩
  obtain ⟨d,m,_⟩ := am_total w rt u
  exact .inr ⟨d,rr_norm w tu m,ag_distrib w neg tt m (am_zero_right w rt)⟩

end

/-! ## ReturnOrderProduct -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h m x y z w u t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ro_zero : ro_real_square Q e o o := ⟨o,am_star_zero,am_zero_left⟩

theorem ro_unit (w : rw_marked Q e o f M D P) : ro_positive Q e o e :=
  ⟨⟨e,am_star_one,am_one_left⟩,am_one_live w⟩

theorem ro_self (w : rw_marked Q e o f M D P) (h : ro_real_square Q e o a) :
    am_star Q e o a a := by
  obtain ⟨_,s,m⟩ := h
  exact am_anti w s s m m

theorem ro_transport (w : rw_marked Q e o f M D P) (h : ro_real_square Q e o a)
    (r : SameRow Q a b) : ro_real_square Q e o b := by
  obtain ⟨x,s,m⟩ := h
  exact ⟨x,s,am_move w m am_refl am_refl r⟩

theorem ro_product (w : rw_marked Q e o f M D P) (a1 : ro_real_square Q e o a)
    (b1 : ro_real_square Q e o b) (ab : am_mul Q e o a b c) : ro_real_square Q e o c := by
  obtain ⟨x,sx,xx⟩ := a1
  obtain ⟨y,sy,yy⟩ := b1
  obtain ⟨z,xy,_⟩ := am_total w (am_star_axis w sx) y
  exact ⟨z,am_anti w sx sy xy (ah_reverse w (am_star_axis w sy) xy),
    rr_square_product w xx yy xy ab⟩

theorem ro_inv_fixed (w : rw_marked Q e o f M D P) (s : am_star Q e o x x)
    (xr : am_mul Q e o x y e) (ry : Aligned Q e y) : am_star Q e o y y := by
  obtain ⟨t,rt,yt,_⟩ := am_star_total w ry
  obtain ⟨u,xt,_⟩ := am_total w (am_star_axis w s) t
  have eu := am_star_congr w am_star_one (am_anti w s yt xr (ah_reverse w rt xt)) am_refl
  have nx : ¬ SameRow Q x o := fun h => am_one_live w ((am_zero w xr).mpr (.inl h))
  exact am_star_move w yt am_refl ((am_cancel w nx xt xr).mpr (am_rev eu))

theorem ro_quot (w : rw_marked Q e o f M D P) (b1 : ro_real_square Q e o b)
    (c1 : ro_real_square Q e o c) (nb : ¬ SameRow Q b o) (ab : am_mul Q e o a b c) :
    ro_real_square Q e o a := by
  have rb := am_star_axis w (ro_self w b1)
  obtain ⟨x,s,xx⟩ := b1
  have nx : ¬ SameRow Q x o := fun h => nb ((am_zero w xx).mpr (.inl h))
  obtain ⟨y,ry,_,_,xy,_,_⟩ := am_inverse w (am_star_axis w s) nx
  obtain ⟨t,yy,_⟩ := am_total w ry y
  obtain ⟨z,bt,_⟩ := am_total w rb t
  have ze := am_congr w (rr_square_product w xx yy xy bt) am_one_left am_refl am_refl
  have be := am_move w bt am_refl am_refl ze
  exact ro_product w c1 ⟨y,ro_inv_fixed w s xy ry,yy⟩
    (am_compose w ab be (am_one_right w (ad_axis w ab)))

end

/-! ## ReturnOrderNorm -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- Squared norm of x + i y, directly in the scalar row operations. -/
theorem ro_norm_sum (w : rw_marked Q e o f M D P)
    (sx : am_star Q e o x x) (sy : am_star Q e o y y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (s : IntrinsicSum Q a b c) (ij : am_star Q e o i j)
    (neg : IntrinsicSum Q i j o) (inv : am_mul Q e o i j e)
    (iy : am_mul Q e o i y u) (jy : am_mul Q e o j y v)
    (xu : IntrinsicSum Q x u z) (xv : IntrinsicSum Q x v t) :
    am_star Q e o z t ∧ am_mul Q e o z t c := by
  have rx := am_star_axis w sx
  have ry := am_star_axis w sy
  have ri := ad_axis w iy
  have sv := am_anti w ij sy iy (ah_reverse w ry jy)
  have st := ap_star_add w sx sv xu xv
  obtain ⟨d,iv,_⟩ := am_total w ri v
  have vy := am_move w iv am_refl am_refl (am_rev (am_assoc w inv jy am_one_left iv))
  have uv := am_compose w (ah_reverse w ry iy) vy yy
  obtain ⟨h,xu',_⟩ := am_total w rx u
  obtain ⟨k,xv',_⟩ := am_total w rx v
  have vu := an_swap w (ad_right w (an_group w) neg iy jy am_zero_left)
  have kh := ag_distrib w vu xv' xu' (am_zero_right w rx)
  obtain ⟨l,zt,_⟩ := am_total w (am_star_axis w st) t
  have ao := ((an_group w).reversible.zero (ra_origin w) a).2
  have ab := az_expand w xu xv zt xx xv' (ah_reverse w (am_star_axis w sv) xu') uv kh ao
  exact ⟨st,am_move w zt am_refl am_refl ((an_group w).single ab s)⟩

theorem ro_add (w : rw_marked Q e o f M D P)
    (a1 : ro_real_square Q e o a) (b1 : ro_real_square Q e o b)
    (s : IntrinsicSum Q a b c) : ro_real_square Q e o c := by
  obtain ⟨x,sx,xx⟩ := a1
  obtain ⟨y,sy,yy⟩ := b1
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨i,j,_,_,_,_,inv,_,_,ij,neg,_⟩ := an_quarter w en
  obtain ⟨u,iy,_⟩ := am_total w (am_star_axis w ij) y
  obtain ⟨v,jy,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) y
  obtain ⟨_,xu⟩ := g.reversible.total x u
  obtain ⟨_,xv⟩ := g.reversible.total x v
  obtain ⟨st,m⟩ := ro_norm_sum w sx sy xx yy s ij neg inv iy jy xu xv
  exact rr_norm w st m

theorem ro_diag (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x x a) : ro_real_square Q e o a := by
  obtain ⟨c,d,y,rc,rd,df,s⟩ := av_coordinates w x
  obtain ⟨i,_,ci,_⟩ := am_star_total w rc
  obtain ⟨j,_,dj,_⟩ := am_star_total w rd
  obtain ⟨u,m,_⟩ := am_total w rc i
  obtain ⟨v,n,_⟩ := am_total w rd j
  obtain ⟨b,t⟩ := (an_group w).reversible.total u v
  exact ro_transport w (ro_add w (rr_norm w ci m) (rr_norm w dj n) t)
    (ap_unique w (ap_formula w s df s df ci dj m n t) p)

end

/-! ## ReturnOrderCone -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- The Euclidean cone is pointed. Insert two square roots as the
    coordinates of a point and use anisotropy of the recovered pairing. -/
theorem ro_proper (w : rw_marked Q e o f M D P)
    (sa : ro_real_square Q e o a) (sb : ro_real_square Q e o b)
    (s : IntrinsicSum Q a b o) : SameRow Q a o ∧ SameRow Q b o := by
  obtain ⟨x,sx,xx⟩ := sa
  obtain ⟨y,sy,yy⟩ := sb
  obtain ⟨v,yf,_⟩ := am_total w (am_star_axis w sy) f
  obtain ⟨z,xv⟩ := (an_group w).reversible.total x v
  have zz := ap_formula w xv yf xv yf sx sy xx yy s
  have zo := (ah_anisotropic w zz).mp am_refl
  have empty := ((an_group w).reversible.zero (ra_origin w) o).1
  obtain ⟨xo,yo⟩ := (av_same w xv yf (am_star_axis w sx) empty am_zero_left (am_null w)).mp zo
  exact ⟨(am_zero w xx).mpr (.inl xo),(am_zero w yy).mpr (.inl yo)⟩

theorem ro_rise (w : rw_marked Q e o f M D P)
    (sa : ro_real_square Q e o a) (pb : ro_positive Q e o b)
    (s : IntrinsicSum Q a b c) : ro_positive Q e o c :=
  ⟨ro_add w sa pb.1 s,fun co => pb.2 (ro_proper w sa pb.1 ((ag_rows w am_refl am_refl co).mp s)).2⟩

theorem ro_times (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (m : am_mul Q e o a b c) : ro_positive Q e o c :=
  ⟨ro_product w pa.1 pb.1 m,aq_live w m pa.2 pb.2⟩

theorem ro_cases (w : rw_marked Q e o f M D P) (x : X) :
    SameRow Q x o ∨ ¬ SameRow Q x o := by
  rcases ag_classify w x with z|⟨k,t⟩
  · exact .inl ((am_is_zero w).mp z)
  exact .inr (fun r => ra_origin w _ ((r k).mp t))

theorem ro_pos_transfer (w : rw_marked Q e o f M D P) (p : ro_positive Q e o a)
    (ab : SameRow Q a b) : ro_positive Q e o b :=
  ⟨ro_transport w p.1 ab,fun h => p.2 (am_trans ab h)⟩

theorem ro_trichotomy (w : rw_marked Q e o f M D P) (s : am_star Q e o a a) :
    SameRow Q a o ∨ ro_positive Q e o a ∨ ∃ b, ro_positive Q e o b ∧ IntrinsicSum Q a b o := by
  rcases ro_cases w a with z|h
  · exact .inl z
  rcases rr_sign w s with p|⟨b,p,t⟩
  · exact .inr (.inl ⟨p,h⟩)
  have oo := ((an_group w).reversible.zero (ra_origin w) o).1
  exact .inr (.inr ⟨b,⟨p,fun bo =>
    h ((an_group w).cancel ((ag_rows w bo am_refl am_refl).mp (an_swap w t)) oo am_refl)⟩,t⟩)

theorem ro_difference (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sc : am_star Q e o c c)
    (s : IntrinsicSum Q a b c) : am_star Q e o b b := by
  have rb := az_diff_axis w (am_star_axis w sa) (am_star_axis w sc) s
  obtain ⟨x,_,bx,_⟩ := am_star_total w rb
  obtain ⟨u,t⟩ := (an_group w).reversible.total a x
  have uc := am_star_congr w (ap_star_add w sa bx s t) sc am_refl
  exact am_star_move w bx am_refl ((an_group w).cancel t s uc)

theorem ro_back (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a b c) (t : IntrinsicSum Q b d o) : IntrinsicSum Q c d a := by
  obtain ⟨r,cd⟩ := (an_group w).reversible.total c d
  have ao := ((an_group w).reversible.zero (ra_origin w) a).2
  exact (ag_rows w am_refl am_refl ((an_group w).single (az_rotate w s t cd) ao)).mp cd

end

/-! ## ReturnOrderMeasure -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k m x y w u t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {q r s : X}

/-- A zero product of the two self-pairings forces a zero cross
    product and aligned inputs. This case needs no division. -/
theorem rm_null (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) (hr : SameRow Q r o) :
    SameRow Q s o ∧ Aligned Q x y := by
  rcases (am_zero w ab).mp hr with ha|hb
  · have hx := (ah_anisotropic w xx).mp ha
    have hd := ap_unique w yx (ap_null w ((am_is_zero w).mpr hx) y)
    exact ⟨(am_zero w cd).mpr (.inr hd),
      total_aligned_flip (am_along (rw_align (zero_axis (ra_origin w))) (am_rev hx))⟩
  have hy := (ah_anisotropic w yy).mp hb
  have hc := ap_unique w xy (ap_null w ((am_is_zero w).mpr hy) x)
  exact ⟨(am_zero w cd).mpr (.inl hc),
    am_along (rw_align (zero_axis (ra_origin w))) (am_rev hy)⟩

/-- Translate the square gap into both equality and strict comparison. -/
theorem rm_compare (w : rw_marked Q e o f M D P)
    (sj : IntrinsicSum Q s j r) (sq : ro_real_square Q e o j) :
    (SameRow Q s r ↔ SameRow Q j o) ∧ (ro_less Q e o s r ↔ ¬ SameRow Q j o) := by
  have g := an_group w
  have so := (g.reversible.zero (ra_origin w) s).2
  refine ⟨⟨fun h => g.cancel sj so (am_rev h),
    fun h => g.single so ((ag_rows w am_refl h am_refl).mp sj)⟩,?_,
    fun h => ⟨j,⟨sq,h⟩,sj⟩⟩
  rintro ⟨u,⟨_,nu⟩,su⟩ h
  exact nu (am_trans (g.cancel su sj am_refl) h)

/-- Cauchy-Schwarz, including zero vectors. The difference is a
    square in the fixed part and vanishes exactly at alignment. -/
theorem rm_cauchy (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    (∃ j, ro_real_square Q e o j ∧ IntrinsicSum Q s j r) ∧
      (SameRow Q s r ↔ Aligned Q x y) ∧ (ro_less Q e o s r ↔ ¬ Aligned Q x y) := by
  have gap : ∃ j, ro_real_square Q e o j ∧ IntrinsicSum Q s j r ∧
      (SameRow Q j o ↔ Aligned Q x y) := by
    rcases ag_classify w r with hr|⟨k,rk⟩
    · have rz := (am_is_zero w).mp hr
      obtain ⟨sz,al⟩ := rm_null w xx yy xy yx ab cd rz
      have so := ((an_group w).reversible.zero (ra_origin w) s).2
      exact ⟨o,⟨o,am_star_zero,am_zero_left⟩,
        (ag_rows w am_refl am_refl (am_trans sz (am_rev rz))).mp so,
        fun _ => al, fun _ => am_refl⟩
    have nr : ¬ SameRow Q r o := fun h => ra_origin w k ((h k).mp rk)
    obtain ⟨q,t,p,_⟩ := (aq_domain w xx yy).mp
      ⟨fun h => nr ((am_zero w ab).mpr (.inl h)),
        fun h => nr ((am_zero w ab).mpr (.inr h))⟩
    obtain ⟨_,j,qr,js⟩ := (aq_spread w xx yy xy yx ab cd).mp ⟨t,p⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,vv,_,_,qv⟩ := aq_projection w p xx
    have m := am_compose w qv ab qr
    exact ⟨j,ro_product w (ro_diag w vv) (ro_diag w yy) m,an_swap w js,
      fun h => (aq_zero w p).mp (((am_zero w qr).mp h).resolve_right nr),
      fun h => (am_zero w qr).mpr (.inl ((aq_zero w p).mpr h))⟩
  obtain ⟨j,sq,sj,h⟩ := gap
  obtain ⟨eq,lt⟩ := rm_compare w sj sq
  exact ⟨⟨j,sq,sj⟩,eq.trans h,lt.trans (not_congr h)⟩

end

/-! ## ReturnOrderStrict -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem ro_lt_rows (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : ro_less Q e o a b := by
  obtain ⟨z,p,t⟩ := h
  exact ⟨z,p,(ag_rows w xa am_refl yb).mp t⟩

theorem ro_strict (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y) : ¬ SameRow Q x y := by
  obtain ⟨z,p,t⟩ := h
  exact fun r => p.2 ((an_group w).cancel t
    (((an_group w).reversible.zero (ra_origin w) x).2) (am_rev r))

theorem ro_trans (w : rw_marked Q e o f M D P)
    (h : ro_less Q e o x y) (k : ro_less Q e o y z) : ro_less Q e o x z := by
  obtain ⟨a,p,s⟩ := h
  obtain ⟨b,r,t⟩ := k
  obtain ⟨c,ab⟩ := (an_group w).reversible.total a b
  exact ⟨c,ro_rise w p.1 r ab,az_rotate w s ab t⟩

theorem ro_reverse (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y) :
    ¬ ro_less Q e o y x := fun k => ro_strict w (ro_trans w h k) am_refl

theorem ro_total (w : rw_marked Q e o f M D P)
    (sx : am_star Q e o x x) (sy : am_star Q e o y y) :
    SameRow Q x y ∨ ro_less Q e o x y ∨ ro_less Q e o y x := by
  obtain ⟨d,s⟩ := (an_group w).reversible.onto x y
  rcases ro_trichotomy w (ro_difference w sx sy s) with z|p|⟨u,p,t⟩
  · exact .inl ((an_group w).single (((an_group w).reversible.zero (ra_origin w) x).2)
      ((ag_rows w am_refl z am_refl).mp s))
  · exact .inr (.inl ⟨d,p,s⟩)
  exact .inr (.inr ⟨u,p,ro_back w s t⟩)

theorem ro_pos_iff (w : rw_marked Q e o f M D P) : ro_positive Q e o x ↔ ro_less Q e o o x := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  refine ⟨fun h => ⟨x,h,(zero x).1⟩,?_⟩
  rintro ⟨u,p,s⟩
  exact ro_pos_transfer w p ((an_group w).single (zero u).1 s)

theorem ro_dilate (w : rw_marked Q e o f M D P)
    (p : ro_positive Q e o a) (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) :
    ro_less Q e o x y ↔ ro_less Q e o u v := by
  constructor
  · rintro ⟨d,h,t⟩
    obtain ⟨z,ad,_⟩ := am_total w (ad_axis w ax) d
    exact ⟨z,ro_times w p h ad,ag_distrib w t ax ad ay⟩
  rintro ⟨d,h,t⟩
  obtain ⟨b,rb,nb,_,_,ba,_⟩ := am_inverse w (ad_axis w ax) p.2
  have pb : ro_positive Q e o b := ⟨ro_quot w p.1 (ro_unit w).1 p.2 ba,nb⟩
  obtain ⟨i,bu,_⟩ := am_total w rb u
  obtain ⟨j,bv,_⟩ := am_total w rb v
  obtain ⟨k,bd,_⟩ := am_total w rb d
  exact ro_lt_rows w ⟨k,ro_times w pb h bd,ag_distrib w t bu bd bv⟩
    (am_rev (am_assoc w ba ax am_one_left bu)) (am_rev (am_assoc w ba ay am_one_left bv))

end

/-! ## ReturnOrderCounting -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h x y z w u t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem roc_nonnegative (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    ro_real_square Q e o a :=
  h (ro_real_square Q e o) (fun _ r => ro_transport w ro_zero (am_rev r))
    (fun _ _ u s => ro_add w u (ro_unit w).1 s)

theorem roc_live (w : rw_marked Q e o f M D P) (h : rc_count Q e o a)
    (s : IntrinsicSum Q a e b) : ¬ SameRow Q b o :=
  (ro_rise w (roc_nonnegative w h) (ro_unit w) s).2

theorem roc_next (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a e b) :
    ro_less Q e o a b := ⟨e,ro_unit w,s⟩

theorem roc_gap (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) : ro_less Q e o x y ↔
      ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q x d y := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  have equal {a b d} (s : IntrinsicSum Q a d b) (z : SameRow Q d o) :
      SameRow Q a b := (an_group w).single (zero a).2 ((ag_rows w am_refl z am_refl).mp s)
  constructor
  · intro p
    obtain ⟨d,hd,t|t⟩ := rc_distance w hx hy
    · exact ⟨d,hd,fun z => ro_strict w p (equal t z),t⟩
    exact (ro_reverse w p ⟨d,⟨roc_nonnegative w hd,fun z =>
      ro_strict w p (am_rev (equal t z))⟩,t⟩).elim
  rintro ⟨d,hd,n,t⟩
  exact ⟨d,⟨roc_nonnegative w hd,n⟩,t⟩

end

/-! ## RowDepth -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c h i j k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {J P U V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {I : Y}
variable {I₀ I₁ I₂ I₃ I₄ : X → Prop}

/-- Intersect a set of remaining names with a contact row. To count as a
    cut the intersection must lose a name that was previously present. -/
def rd_cut (Q : X → X → Prop) (I J : X → Prop) :=
  ∃ r v, I v ∧ ¬ Q r v ∧ ∀ x, J x ↔ I x ∧ Q r x

/-- Start with all names, counting one unit per strict cut. -/
def rd_depth (Q : X → X → Prop) (e o : X) (I : X → Prop) (a : X) :=
  ∀ R : (X → Prop) → X → Prop,
    (∀ x, SameRow Q x o → R (fun _ => True) x) →
    (∀ U V x y, R U x → rd_cut Q U V → IntrinsicSum Q x e y → R V y) → R I a

/-- Allow every possible sequence of cuts, including ones that stop early. -/
def rd_possible (Q : X → X → Prop) (e o a : X) :=
  ∃ I, rd_depth Q e o I a

def rd_height (Q : X → X → Prop) (e o a : X) :=
  rd_possible Q e o a ∧ ∀ x, rd_possible Q e o x →
    SameRow Q x a ∨ ro_less Q e o x a

def rd_terminal (Q : X → X → Prop) (e o a : X) :=
  rd_possible Q e o a ∧ ∀ x, IntrinsicSum Q a e x → ¬ rd_possible Q e o x

theorem rd_seed (r : SameRow Q a o) :
    rd_depth Q e o (fun _ => True) a :=
  fun _ start _ => start a r

theorem rd_step (p : rd_depth Q e o I₀ x)
    (k : rd_cut Q I₀ I₁) (s : IntrinsicSum Q x e y) : rd_depth Q e o I₁ y :=
  fun R start step => step I₀ I₁ x y (p R start step) k s

/-- The first two rows are distinguished by u. Two common contacts of
    these rows must agree on all readings, even with repeated names. -/
theorem rd_common (w : rw_marked Q e o f M D P)
    (au : Q a u) (bu : ¬ Q b u) (ax : Q a x) (bx : Q b x)
    (ay : Q a y) (by' : Q b y) : SameRow Q x y := by
  have off : ¬ Aligned Q a b := by
    intro h
    rcases rw_line.mpr h with same|empty
    · exact bu ((same u).mp au)
    exact empty ⟨x,ax,bx⟩
  exact af_separate w (fun n => n x ax) (fun n => n x bx) off
    (rb_shift_meet w.1 (w.1 _ _ ax) (w.1 _ _ ay))
    (rb_shift_meet w.1 (w.1 _ _ bx) (w.1 _ _ by'))

/-- There cannot be four consecutive strict cuts even starting with a
    restricted set. The last two would distinguish two common contacts. -/
theorem rd_no_four (w : rw_marked Q e o f M D P)
    (p : rd_cut Q I₀ I₁) (q : rd_cut Q I₁ I₂)
    (r : rd_cut Q I₂ I₃) (s : rd_cut Q I₃ I₄) : False := by
  obtain ⟨a,_,_,_,i⟩ := p
  obtain ⟨b,u,iu,bu,j⟩ := q
  obtain ⟨c,v,jv,cv,k⟩ := r
  obtain ⟨_,t,kt,_⟩ := s
  obtain ⟨iv,bv⟩ := (j v).mp jv
  obtain ⟨jt,ct⟩ := (k t).mp kt
  obtain ⟨it,bt⟩ := (j t).mp jt
  have vt := rd_common w ((i u).mp iu).2 bu ((i v).mp iv).2 bv ((i t).mp it).2 bt
  exact cv ((rw_column w.1 vt).mpr ct)

/-- Cutting by e, then f, then the blank row removes o, a first-axis
    projection, and a point at the crossing of the two live rows. -/
theorem rd_three (w : rw_marked Q e o f M D P) :
    rd_cut Q (fun _ => True) (Q e) ∧
    rd_cut Q (Q e) (fun x => Q e x ∧ Q f x) ∧
    rd_cut Q (fun x => Q e x ∧ Q f x) (fun _ => False) := by
  have z := ra_origin w
  obtain ⟨x,xe⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  have turn := w.2.2.2.2.1
  obtain ⟨y,yx⟩ := turn.right x
  have yf := (turn.edge yx w.2.2.2.2.2.1).mpr xe
  obtain ⟨k,xk,ky⟩ := af_cross w x y
  obtain ⟨v,fv,xv⟩ := af_foot w x
  have ev := w.1 _ _ ((xv e (.inl rfl)).mp xe)
  have miss : ¬ Q f v := fun h => z f ((fv f (.inl rfl)).mpr (w.1 _ _ h))
  have ek := w.1 _ _ ((xk e (.inl rfl)).mp xe)
  have fk := w.1 _ _ ((ky f (.inl rfl)).mpr yf)
  exact ⟨⟨e,o,True.intro,fun h => z e (w.1 _ _ h),fun _ => ⟨fun h =>
      ⟨True.intro,h⟩,fun h => h.2⟩⟩,
    ⟨f,v,ev,miss,fun _ => Iff.rfl⟩,
    ⟨o,k,⟨ek,fk⟩,z k,fun t => ⟨False.elim,fun h => z t h.2⟩⟩⟩

/-- The count attached to a branch is preserved if one replaces the
    final name by another representative of the same row. -/
theorem rd_move (w : rw_marked Q e o f M D P) (p : rd_possible Q e o a)
    (r : SameRow Q a b) : rd_possible Q e o b := by
  obtain ⟨I,h⟩ := p
  refine ⟨I,h (fun V x => ∀ y, SameRow Q x y → rd_depth Q e o V y)
    (fun _ z _ t => rd_seed (am_trans (am_rev t) z)) ?_ b r⟩
  exact fun _ _ x _ hx cut s _ t => rd_step (hx x am_refl) cut
    ((ag_rows w am_refl am_refl t).mp s)

/-- The strict intersection depth never exceeds the third count.
    The induction tracks the chain of cuts at each stage. -/
theorem rd_bound (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) (p : rd_possible Q e o a) :
    SameRow Q a o ∨ SameRow Q a e ∨ SameRow Q a b ∨ SameRow Q a c := by
  obtain ⟨I,h⟩ := p
  let start : X → Prop := fun _ => True
  let level (V : X → Prop) (x : X) :=
    (SameRow Q x o ∧ V = start) ∨
    (SameRow Q x e ∧ rd_cut Q start V) ∨
    (SameRow Q x b ∧ ∃ J, rd_cut Q start J ∧ rd_cut Q J V) ∨
    (SameRow Q x c ∧ ∃ J K, rd_cut Q start J ∧ rd_cut Q J K ∧ rd_cut Q K V)
  have advance {u v x y : X} (same : SameRow Q x u) (s : IntrinsicSum Q x e y)
      (next : IntrinsicSum Q u e v) : SameRow Q y v :=
    (an_group w).single ((ag_rows w same am_refl am_refl).mp s) next
  have bound : level I a := by
    apply h level (fun _ r => .inl ⟨r,rfl⟩)
    rintro U V x y (⟨r,rfl⟩|⟨r,p⟩|⟨r,_,p,q⟩|⟨_,_,_,p,q,t⟩) k s
    · exact .inr (.inl ⟨advance r s (((an_group w).reversible.zero (ra_origin w) e).1),k⟩)
    · exact .inr (.inr (.inl ⟨advance r s ee,_,p,k⟩))
    · exact .inr (.inr (.inr ⟨advance r s be,_,_,p,q,k⟩))
    exact (rd_no_four w p q t k).elim
  rcases bound with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩|⟨r,_⟩
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl r))
  exact .inr (.inr (.inr r))

theorem rd_range (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) :
    rd_possible Q e o a ↔ SameRow Q a o ∨ SameRow Q a e ∨ SameRow Q a b ∨ SameRow Q a c := by
  obtain ⟨i,j,k⟩ := rd_three w
  have zero : rd_depth Q e o (fun _ => True) o := rd_seed am_refl
  have one := rd_step zero i (((an_group w).reversible.zero (ra_origin w) e).1)
  have two := rd_step one j ee
  have three := rd_step two k be
  refine ⟨rd_bound w ee be,?_⟩
  rintro (r|r|r|r)
  · exact ⟨_,rd_seed r⟩
  · exact rd_move w ⟨_,one⟩ (am_rev r)
  · exact rd_move w ⟨_,two⟩ (am_rev r)
  exact rd_move w ⟨_,three⟩ (am_rev r)

theorem rd_max (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c)
    (p : rd_possible Q e o a) : SameRow Q a c ∨ ro_less Q e o a c := by
  have low := (ro_pos_iff w).mp (ro_unit w)
  have mid := ro_trans w (roc_next w ee) (roc_next w be)
  rcases rd_bound w ee be p with r|r|r|r
  · exact .inr (ro_lt_rows w (ro_trans w low mid) (am_rev r) am_refl)
  · exact .inr (ro_lt_rows w mid (am_rev r) am_refl)
  · exact .inr (ro_lt_rows w (roc_next w be) (am_rev r) am_refl)
  exact .inl r

/-- The maximum feasible count is uniquely determined as a row. The
    predicate that defines it does not mention a designated exponent. -/
theorem rd_height_iff (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) :
    rd_height Q e o a ↔ SameRow Q a c := by
  have top : rd_possible Q e o c :=
    (rd_range w ee be).mpr (.inr (.inr (.inr am_refl)))
  constructor
  · intro h
    rcases rd_max w ee be h.1 with r|lt
    · exact r
    exact am_rev ((h.2 c top).resolve_right (ro_reverse w lt))
  intro r
  refine ⟨rd_move w top (am_rev r),fun x p => ?_⟩
  rcases rd_max w ee be p with s|lt
  · exact .inl (am_trans s (am_rev r))
  exact .inr (ro_lt_rows w lt am_refl (am_rev r))

/-- A stop tests all branches, not only the final set of one branch.
    It needs only contact, row agreement and the reconstructed addition. -/
theorem rd_terminal_iff (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) :
    rd_terminal Q e o a ↔ SameRow Q a c := by
  constructor
  · intro t
    have next {u v : X} (r : SameRow Q a u) (s : IntrinsicSum Q u e v)
        (p : rd_possible Q e o v) : False :=
      t.2 v ((ag_rows w r am_refl am_refl).mpr s) p
    rcases rd_bound w ee be t.1 with r|r|r|r
    · exact (next r (((an_group w).reversible.zero (ra_origin w) e).1)
        ((rd_range w ee be).mpr (.inr (.inl am_refl)))).elim
    · exact (next r ee ((rd_range w ee be).mpr (.inr (.inr (.inl am_refl))))).elim
    · exact (next r be ((rd_range w ee be).mpr (.inr (.inr (.inr am_refl))))).elim
    exact r
  intro r
  have top := (rd_height_iff w ee be).mpr r
  refine ⟨top.1,fun x s p => ?_⟩
  have rise := roc_next w s
  exact ro_strict w rise (am_rev ((top.2 x p).resolve_right (ro_reverse w rise)))

end

/-! ## ReturnOrderPower -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}
variable {n p q r s : X}

/-- For each scalar base, the least graph containing every representative
    of (zero, unit) and closed under successor with multiplication.
    Its exponent domain is derived below. -/
def rpow_at (Q : X → X → Prop) (e o x a y : X) :=
  Aligned Q e x ∧
    ∀ R : X → X → Prop,
      (∀ b u, SameRow Q b o → SameRow Q u e → R b u) →
      (∀ b c u v, R b u → IntrinsicSum Q b e c → am_mul Q e o x u v → R c v) →
      R a y

theorem rpow_null (ax : Aligned Q e x) (ao : SameRow Q a o) (ye : SameRow Q y e) :
    rpow_at Q e o x a y := ⟨ax,fun _ zero _ => zero a y ao ye⟩

theorem rpow_zero (ax : Aligned Q e x) : rpow_at Q e o x o e :=
  rpow_null ax am_refl am_refl

theorem rpow_succ (h : rpow_at Q e o x a y) (s : IntrinsicSum Q a e b)
    (m : am_mul Q e o x y z) : rpow_at Q e o x b z :=
  ⟨h.1,fun R zero step => step a b y z (h.2 R zero step) s m⟩

theorem rpow_induct (h : rpow_at Q e o x a y) (R : X → X → Prop)
    (zero : ∀ b u, SameRow Q b o → SameRow Q u e → R b u)
    (step : ∀ b c u v, rpow_at Q e o x b u → R b u →
      IntrinsicSum Q b e c → am_mul Q e o x u v → R c v) : R a y :=
  (h.2 (fun b u => rpow_at Q e o x b u ∧ R b u)
    (fun b u bo ue => ⟨rpow_null h.1 bo ue,zero b u bo ue⟩)
    (fun b c u v p s m => ⟨rpow_succ p.1 s m,step b c u v p.1 p.2 s m⟩)).2

theorem rpow_cases (h : rpow_at Q e o x a y) :
    (SameRow Q a o ∧ SameRow Q y e) ∨
      ∃ b u, rpow_at Q e o x b u ∧ IntrinsicSum Q b e a ∧ am_mul Q e o x u y :=
  rpow_induct h (fun a y => (SameRow Q a o ∧ SameRow Q y e) ∨
    ∃ b u, rpow_at Q e o x b u ∧ IntrinsicSum Q b e a ∧ am_mul Q e o x u y)
    (fun _ _ ao ye => .inl ⟨ao,ye⟩) (fun b _ u _ p _ s m => .inr ⟨b,u,p,s,m⟩)

theorem rpow_count (h : rpow_at Q e o x a y) : rc_count Q e o a :=
  h.2 (fun a _ => rc_count Q e o a)
    (fun _ _ ao _ => rc_null ao) (fun _ _ _ _ p s _ => rc_succ p s)

theorem rpow_axis (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y) :
    Aligned Q e y :=
  h.2 (fun _ y => Aligned Q e y)
    (fun _ _ _ ye => am_along am_unit (am_rev ye)) (fun _ _ _ _ p _ m => am_closed w m p)

theorem rpow_base (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (xt : SameRow Q x t) : rpow_at Q e o t a y :=
  h.2 (rpow_at Q e o t) (fun _ _ => rpow_null (am_along h.1 xt))
    (fun _ _ _ _ p s m => rpow_succ p s (am_move w m xt am_refl am_refl))

theorem rpow_move (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (xt : SameRow Q x t) (ab : SameRow Q a b) (yz : SameRow Q y z) :
    rpow_at Q e o t b z := by
  rcases rpow_cases (rpow_base w h xt) with ⟨ao,ye⟩|⟨c,u,p,s,m⟩
  · exact rpow_null (am_along h.1 xt) (am_trans (am_rev ab) ao) (am_trans (am_rev yz) ye)
  exact rpow_succ p ((ag_rows w am_refl am_refl ab).mp s) (am_move w m am_refl am_refl yz)

/-- At zero exponent, a successor derivation would contradict strict
    growth on the generated rows. -/
theorem rpow_zero_iff (w : rw_marked Q e o f M D P) (ax : Aligned Q e x)
    (ao : SameRow Q a o) : rpow_at Q e o x a y ↔ SameRow Q y e := by
  refine ⟨?_,rpow_null ax ao⟩
  intro h
  rcases rpow_cases h with ⟨_,ye⟩|⟨_,_,p,s,_⟩
  · exact ye
  exact (roc_live w (rpow_count p) s ao).elim

theorem rpow_congr (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (j : rpow_at Q e o t b z) (xt : SameRow Q x t) (ab : SameRow Q a b) :
    SameRow Q y z := by
  refine rpow_induct h (fun a y => ∀ b z, rpow_at Q e o t b z →
    SameRow Q a b → SameRow Q y z) ?_ ?_ b z j ab
  · intro a y ao ye b z p r
    exact am_trans ye (am_rev ((rpow_zero_iff w p.1 (am_trans (am_rev r) ao)).mp p))
  intro a c y u p ih s m b z k r
  rcases rpow_cases k with ⟨bo,_⟩|⟨d,v,q,l,n⟩
  · exact (roc_live w (rpow_count p) s (am_trans r bo)).elim
  exact am_congr w m n xt (ih d v q (rc_injective w s l r))

theorem rpow_unique (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a y) (j : rpow_at Q e o x a z) : SameRow Q y z :=
  rpow_congr w h j am_refl am_refl

theorem rpow_total (w : rw_marked Q e o f M D P) (ax : Aligned Q e x)
    (ha : rc_count Q e o a) :
    ∃ y, Aligned Q e y ∧ rpow_at Q e o x a y ∧
      ∀ z, rpow_at Q e o x a z → SameRow Q z y := by
  suffices ∃ y, rpow_at Q e o x a y by
    obtain ⟨y,h⟩ := this
    exact ⟨y,rpow_axis w h,h,fun _ k => rpow_unique w k h⟩
  refine ha (fun b => ∃ u, rpow_at Q e o x b u)
    (fun _ bo => ⟨e,rpow_null ax bo am_refl⟩) ?_
  rintro b c ⟨u,p⟩ s
  obtain ⟨v,m,_⟩ := am_total w ax u
  exact ⟨v,rpow_succ p s m⟩

theorem rpow_step (w : rw_marked Q e o f M D P) (h : rpow_at Q e o x a y)
    (s : IntrinsicSum Q a e b) : rpow_at Q e o x b z ↔ am_mul Q e o x y z := by
  refine ⟨?_,rpow_succ h s⟩
  intro p
  obtain ⟨v,m,_⟩ := am_total w h.1 y
  exact am_move w m am_refl am_refl (rpow_unique w (rpow_succ h s m) p)

theorem rpow_one (w : rw_marked Q e o f M D P) (ax : Aligned Q e x) :
    rpow_at Q e o x e x :=
  rpow_succ (rpow_zero ax) ((an_group w).reversible.zero (ra_origin w) e).1 (am_one_right w ax)

/-- Addition of exponents is multiplication of the corresponding powers. -/
theorem rpow_add (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o x b q)
    (s : IntrinsicSum Q a b c) (m : am_mul Q e o p q z) : rpow_at Q e o x c z := by
  refine rpow_induct h (fun a p => ∀ c z, IntrinsicSum Q a b c → am_mul Q e o p q z →
    rpow_at Q e o x c z) ?_ ?_ c z s m
  · intro a p ao pe c z t k
    have bc := (rc_add_zero w ao).mp (an_swap w t)
    exact rpow_move w j am_refl bc (am_rev (am_congr w k am_one_left pe am_refl))
  intro a d p u pa ih step xp c z t uq
  obtain ⟨l,ba⟩ := (an_group w).reversible.total b a
  obtain ⟨v,pq,_⟩ := am_total w (rpow_axis w pa) q
  obtain ⟨r,xv,_⟩ := am_total w h.1 v
  have lc := (rc_add_step w step ba).mp (an_swap w t)
  exact rpow_succ (ih l v (an_swap w ba) pq) lc
    (am_move w xv am_refl am_refl (am_rev (am_assoc w xp pq uq xv)))

theorem rpow_add_iff (w : rw_marked Q e o f M D P)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o x b q) (s : IntrinsicSum Q a b c) :
    rpow_at Q e o x c z ↔ am_mul Q e o p q z := by
  refine ⟨?_,rpow_add w h j s⟩
  intro k
  obtain ⟨u,m,_⟩ := am_total w (rpow_axis w h) q
  exact am_move w m am_refl am_refl (rpow_unique w (rpow_add w h j s m) k)

/-- Exponentiation also preserves products of scalar bases. -/
theorem rpow_product (w : rw_marked Q e o f M D P) (xy : am_mul Q e o x y z)
    (h : rpow_at Q e o x a p) (j : rpow_at Q e o y a q) :
    rpow_at Q e o z a r ↔ am_mul Q e o p q r := by
  have az := am_closed w xy j.1
  have build : ∃ p q r, rpow_at Q e o x a p ∧ rpow_at Q e o y a q ∧
      rpow_at Q e o z a r ∧ am_mul Q e o p q r := by
    refine (rpow_count h) (fun a => ∃ p q r, rpow_at Q e o x a p ∧
      rpow_at Q e o y a q ∧ rpow_at Q e o z a r ∧ am_mul Q e o p q r) ?_ ?_
    · intro a ao
      exact ⟨e,e,e,rpow_null h.1 ao am_refl,rpow_null j.1 ao am_refl,
        rpow_null az ao am_refl,am_one_left⟩
    rintro a d ⟨p,q,r,px,qy,rz,pq⟩ step
    obtain ⟨u,xp,_⟩ := am_total w h.1 p
    obtain ⟨v,yq,_⟩ := am_total w j.1 q
    obtain ⟨l,yp,_⟩ := am_total w j.1 p
    obtain ⟨t,yr,_⟩ := am_total w j.1 r
    obtain ⟨s,xt,_⟩ := am_total w h.1 t
    have pv := az_exchange w yp (ah_reverse w (rpow_axis w px) yp) pq yq yr
    exact ⟨u,v,s,rpow_succ px step xp,rpow_succ qy step yq,
      rpow_succ rz step (am_compose w xy yr xt),am_compose w xp pv xt⟩
  obtain ⟨u,v,t,ux,vy,tz,uv⟩ := build
  have pq := am_move w uv (rpow_unique w ux h) (rpow_unique w vy j) am_refl
  exact ⟨fun k => am_move w pq am_refl am_refl (rpow_unique w tz k),
    fun m => rpow_move w tz am_refl am_refl (am_congr w pq m am_refl am_refl)⟩

end

/-! ## ReturnOrderFaithful -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h m x y z w u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

theorem rpow_positive (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (p : rpow_at Q e o x a y) : ro_positive Q e o y :=
  p.2 (fun _ u => ro_positive Q e o u)
    (fun _ _ _ ue => ro_pos_transfer w (ro_unit w) (am_rev ue))
    (fun _ _ _ _ ih _ m => ro_times w px ih m)

theorem rpow_above (w : rw_marked Q e o f M D P)
    (ex : ro_less Q e o e x) (p : rpow_at Q e o x a y) (na : ¬ SameRow Q a o) :
    ro_less Q e o e y := by
  have px := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ex)
  refine rpow_induct p (fun b u => ¬ SameRow Q b o → ro_less Q e o e u)
    (fun _ _ bo _ n => (n bo).elim) ?_ na
  intro b c u v h ih _ m _
  have uv := (ro_dilate w (rpow_positive w px h) (am_one_right w (rpow_axis w h))
    (ah_reverse w (rpow_axis w h) m)).mp ex
  rcases ro_cases w b with bo|nb
  · exact ro_lt_rows w uv ((rpow_zero_iff w h.1 bo).mp h) am_refl
  exact ro_trans w (ih nb) uv

/-- Any scalar strictly greater than the mark gives increasing powers
    on the whole generated count domain. -/
theorem rpow_increasing (w : rw_marked Q e o f M D P) (ex : ro_less Q e o e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) (ab : ro_less Q e o a b) :
    ro_less Q e o y z := by
  obtain ⟨d,hd,nd,s⟩ := (roc_gap w (rpow_count p) (rpow_count q)).mp ab
  obtain ⟨u,_,r,_⟩ := rpow_total w p.1 hd
  have px := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ex)
  exact (ro_dilate w (rpow_positive w px p) (am_one_right w (rpow_axis w p))
    ((rpow_add_iff w p r s).mp q)).mp (rpow_above w ex r nd)

theorem rpow_reflect (w : rw_marked Q e o f M D P) (ex : ro_less Q e o e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) :
    SameRow Q y z ↔ SameRow Q a b := by
  refine ⟨?_,rpow_congr w p q am_refl⟩
  intro yz
  rcases ro_total w (rc_self w (rpow_count p)) (rc_self w (rpow_count q)) with r|lt|gt
  · exact r
  · exact (ro_strict w (rpow_increasing w ex p q lt) yz).elim
  exact (ro_strict w (rpow_increasing w ex q p gt) (am_rev yz)).elim

theorem rpow_faithful (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) :
    SameRow Q y z ↔ SameRow Q a b :=
  rpow_reflect w (roc_next w ee) p q

end

/-! ## ReturnOrderExponent -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k m x y z w u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}

/-- Use an internal count as the exponent of the shifted reading. -/
def rgc_eval (Q : X → X → Prop) (e o a x y z : X) :=
  ∃ v u, ap_value Q e o x y v ∧ IntrinsicSum Q e v u ∧ rpow_at Q e o u a z

/-- The other face uses the same exponent and the existing convention
    for the reciprocal at zero. -/
def rgc_partner (Q : X → X → Prop) (e o a x y z : X) :=
  ∃ v b u d, ap_value Q e o x y v ∧ IntrinsicSum Q v b o ∧
    IntrinsicSum Q e b u ∧ rpow_at Q e o u a d ∧ ac_recip Q e o d z

/-- The two successors after the unit give exactly the two
    multiplications used in the cubic shift. -/
theorem rgc_shift (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e b)
    (be : IntrinsicSum Q b e a) :
    (∃ u, IntrinsicSum Q e v u ∧ rpow_at Q e o u a z) ↔ ac_shift Q e o v z := by
  constructor
  · rintro ⟨u,s,p⟩
    obtain ⟨j,m,_⟩ := am_total w p.1 u
    exact ⟨u,j,s,m,(rpow_step w (rpow_succ (rpow_one w p.1) ee m) be).mp p⟩
  rintro ⟨u,j,s,m,n⟩
  exact ⟨u,s,rpow_succ (rpow_succ (rpow_one w (ad_axis w m)) ee m) be n⟩

theorem rgc_third (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e a) :
    (rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ∧
    (rgc_partner Q e o a x y z ↔ ac_partner Q e o x y z) := by
  constructor <;> constructor
  · rintro ⟨v,u,p,s,m⟩
    exact ⟨v,p,(rgc_shift w ee be).mp ⟨u,s,m⟩⟩
  · rintro ⟨v,p,h⟩
    obtain ⟨u,s,m⟩ := (rgc_shift w ee be).mpr h
    exact ⟨v,u,p,s,m⟩
  · rintro ⟨v,k,u,d,p,n,s,m,r⟩
    exact ⟨v,k,d,p,n,(rgc_shift w ee be).mp ⟨u,s,m⟩,r⟩
  rintro ⟨v,k,d,p,n,h,r⟩
  obtain ⟨u,s,m⟩ := (rgc_shift w ee be).mpr h
  exact ⟨v,k,u,d,p,n,s,m,r⟩

theorem rgc_mark (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e v) :
    rgc_eval Q e o a e e z ↔ rpow_at Q e o v a z := by
  refine ⟨?_,fun p => ⟨e,v,ap_scalar w am_unit,ee,p⟩⟩
  rintro ⟨u,k,p,s,m⟩
  have ek := (ag_rows w am_refl (ap_unique w p (ap_scalar w am_unit)) am_refl).mp s
  exact rpow_base w m ((an_group w).single ek ee)

/-- Agreement at the marked entry detects the exponent row.
    Positive exponents can agree on every link and still fail this test. -/
theorem rgc_faithful (w : rw_marked Q e o f M D P)
    (p : rgc_eval Q e o a e e y) (q : rgc_eval Q e o b e e z) :
    SameRow Q y z ↔ SameRow Q a b := by
  obtain ⟨_,ee⟩ := (an_group w).reversible.total e e
  exact rpow_faithful w ee ((rgc_mark w ee).mp p) ((rgc_mark w ee).mp q)

end

/-! ## RowAreaDegree -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p r n g : X}
variable {R₀ : X → X → X → X → Prop}

/-- Reversing the reciprocal twice recovers the original value,
    including the collapsed row. -/
theorem raq_recip (w : rw_marked Q e o f M D P) (r : ac_recip Q e o x y) :
    ac_recip Q e o y x := by
  rcases r with ⟨h,k⟩|t
  · exact .inl ⟨k,h⟩
  exact .inr (am_reverse w t)

/-- At the opposite point the reverse experiment reads the same
    positive powers as the compact experiment at the mark. -/
theorem raq_opposite (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (p : rgc_partner Q e o a n e z) :
    ∃ y, rgc_eval Q e o a e e y ∧ ac_recip Q e o y z := by
  obtain ⟨v,b,u,d,ne,vb,eb,pow,inv⟩ := p
  have vn := ap_unique w ne (ap_scalar w (an_axis w en).1)
  have be := an_unique w ((ag_rows w vn am_refl am_refl).mp vb) (an_swap w en)
  exact ⟨d,⟨e,u,ap_scalar w am_unit,(ag_rows w am_refl be am_refl).mp eb,pow⟩,inv⟩

/-- The compact test at just one nonzero cell recovers the stopping count. -/
theorem raq_forward_count (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (g : rf_value Q R₀ e e e z) :
    rgc_eval Q e o a e e z ↔ rd_terminal Q e o a := by
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have val := (raq_compact w r).mp g
  have p := (rgc_third w ee be).1.mpr val
  exact ⟨fun h => (rd_terminal_iff w ee be).mpr ((rgc_faithful w h p).mp am_refl),
    fun h => (rgc_third w ee ((ag_rows w am_refl am_refl
      ((rd_terminal_iff w ee be).mp h)).mpr be)).1.mpr val⟩

theorem raq_reverse_count (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (en : IntrinsicSum Q e n o) (g : rf_partner Q R₀ e n e z) :
    rgc_partner Q e o a n e z ↔ rd_terminal Q e o a := by
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have val := (raq_partner w r).mp g
  have p := (rgc_third w ee be).2.mpr val
  constructor
  · intro h
    obtain ⟨i,hi,u⟩ := raq_opposite w en h
    obtain ⟨j,hj,v⟩ := raq_opposite w en p
    have ij := ac_recip_unique w (raq_recip w u) (raq_recip w v) am_refl
    exact (rd_terminal_iff w ee be).mpr ((rgc_faithful w hi hj).mp ij)
  intro h
  have ca := am_rev ((rd_terminal_iff w ee be).mp h)
  exact (rgc_third w ee ((ag_rows w am_refl am_refl ca).mp be)).2.mpr val

end

/-! ## RowAreaChoice -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}
variable {p r s n g : X}

theorem rax_degree (w : rw_marked Q e o f M D P) :
    rax_observe Q e (rgc_eval Q e o a) (rgc_partner Q e o b) ↔
      rd_terminal Q e o a ∧ rd_terminal Q e o b := by
  obtain ⟨i,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨j,ej⟩ := (an_group w).reversible.total i e
  constructor
  · rintro ⟨R,r,k,l⟩
    have s := (rax_admission w).mp r
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨u,h,_⟩ := (ac_total w e e).1
    obtain ⟨v,g,_⟩ := (ac_total w n e).2
    have p : rf_value Q R e e e u := fun h₁ h₂ => (raq_compact w s).mpr h h₁ h₂
    have t := (raq_partner w s).mpr g
    exact ⟨(raq_forward_count w s p).mp ((k _ _ _).mpr p),
      (raq_reverse_count w s en t).mp ((l _ _ _).mpr t)⟩
  rintro ⟨ta,tb⟩
  have ia := (ag_rows w am_refl am_refl ((rd_terminal_iff w ee ej).mp ta)).mpr ej
  have ib := (ag_rows w am_refl am_refl ((rd_terminal_iff w ee ej).mp tb)).mpr ej
  exact (rax_formula w).mpr ⟨fun _ _ _ => (rgc_third w ee ia).1,fun _ _ _ => (rgc_third w ee ib).2⟩

end

/-! ## UnitCarry -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k m x y z u v t : X}
variable {A B C H J : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y}
variable {r s n g : X}

/-- A contact correspondence transports the zero branch and both
    components of every paired motion, in either direction. -/
theorem un_mul (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    am_mul Q e o a b c ↔ am_mul R E O A B C := by
  constructor
  · rintro (⟨ao,co⟩|⟨H,J,m,ea,bc⟩)
    · exact .inl ⟨(ir_push_row d da do').mp ao,(ir_push_row d dc do').mp co⟩
    exact .inr ⟨_,_,rw_pair d m,⟨_,_,de,da,ea⟩,⟨_,_,db,dc,bc⟩⟩
  rintro (⟨ao,co⟩|⟨H,J,m,ea,bc⟩)
  · exact .inl ⟨(ir_push_row d da do').mpr ao,(ir_push_row d dc do').mpr co⟩
  exact .inr ⟨_,_,rw_pair d.flip m,⟨_,_,de,da,ea⟩,⟨_,_,db,dc,bc⟩⟩

/-- Covering both sets of labels lets every scalar test be checked
    in the opposite presentation. -/
theorem un_value (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ap_value Q e o a b c ↔ ap_value R E O A B C := by
  constructor
  · intro h
    refine ⟨(ir_aligned d de dc).mp h.1,?_⟩
    intro t u m
    obtain ⟨x,xt⟩ := d.right t
    obtain ⟨y,yu⟩ := d.right u
    exact (d.edge da yu).symm.trans
      ((h.2 ((un_mul d de do' xt db yu).mpr m)).trans (d.edge dc xt))
  intro h
  refine ⟨(ir_aligned d de dc).mpr h.1,?_⟩
  intro t u m
  obtain ⟨x,tx⟩ := d.left t
  obtain ⟨y,uy⟩ := d.left u
  exact (d.edge da uy).trans
    ((h.2 ((un_mul d de do' tx db uy).mp m)).trans (d.edge dc tx).symm)

theorem un_cube (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B : Y} (da : F a A) (db : F b B) :
    ac_shift Q e o a b ↔ ac_shift R E O A B := by
  constructor
  · rintro ⟨x,y,h,m,n⟩
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    exact ⟨u,v,(ir_carry_sum d de da xu).mp h,
      (un_mul d de do' xu xu yv).mp m,(un_mul d de do' xu yv db).mp n⟩
  rintro ⟨u,v,h,m,n⟩
  obtain ⟨x,xu⟩ := d.right u
  obtain ⟨y,yv⟩ := d.right v
  exact ⟨x,y,(ir_carry_sum d de da xu).mpr h,
    (un_mul d de do' xu xu yv).mpr m,(un_mul d de do' xu yv db).mpr n⟩

theorem un_recip (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B : Y} (da : F a A) (db : F b B) :
    ac_recip Q e o a b ↔ ac_recip R E O A B :=
  or_congr (and_congr (ir_push_row d da do') (ir_push_row d db do'))
    (un_mul d de do' da db de)

theorem un_compact (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ac_compact Q e o a b c ↔ ac_compact R E O A B C := by
  constructor
  · rintro ⟨x,v,h⟩
    obtain ⟨y,xy⟩ := d.left x
    exact ⟨y,(un_value d de do' da db xy).mp v,(un_cube d de do' xy dc).mp h⟩
  rintro ⟨y,v,h⟩
  obtain ⟨x,xy⟩ := d.right y
  exact ⟨x,(un_value d de do' da db xy).mpr v,(un_cube d de do' xy dc).mpr h⟩

theorem un_partner (d : Bridge Q R F) (de : F e E) (do' : F o O)
    {A B C : Y} (da : F a A) (db : F b B) (dc : F c C) :
    ac_partner Q e o a b c ↔ ac_partner R E O A B C := by
  constructor
  · rintro ⟨x,y,z,h,s,g,r⟩
    obtain ⟨i,xi⟩ := d.left x
    obtain ⟨j,yj⟩ := d.left y
    obtain ⟨k,zk⟩ := d.left z
    exact ⟨i,j,k,(un_value d de do' da db xi).mp h,(ir_carry_sum d xi yj do').mp s,
      (un_cube d de do' yj zk).mp g,(un_recip d de do' zk dc).mp r⟩
  rintro ⟨i,j,k,h,s,g,r⟩
  obtain ⟨x,xi⟩ := d.right i
  obtain ⟨y,yj⟩ := d.right j
  obtain ⟨z,zk⟩ := d.right k
  exact ⟨x,y,z,(un_value d de do' da db xi).mpr h,(ir_carry_sum d xi yj do').mpr s,
    (un_cube d de do' yj zk).mpr g,(un_recip d de do' zk dc).mpr r⟩

end

/-! ## UnitNorm -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h x w u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
variable {p r s n g : X}

/-- The two possible signs of contact detect the same unit diagonal.
    A negative unit cannot be the square length of a row. -/
theorem un_level (w : rw_marked Q e o f M D P) :
    ap_value Q e o x x e ↔ (Q x x ∨ ∃ n, IntrinsicSum Q x n o ∧ Q n x) := by
  obtain ⟨c,ec,_⟩ := (an_group w).inverse e
  have g := w.2.2.2.2.2.2.2
  have split := an_contact w ec
  constructor
  · intro h
    rcases split with ee|ce
    · exact .inl ((ap_contact h).mpr ee)
    obtain ⟨n,xn,_⟩ := (an_group w).inverse x
    exact .inr ⟨n,xn,(ap_contact (ap_linear w h ((an_left w ec).mpr xn)
      ((an_left w ec).mpr ec))).mpr ce⟩
  intro hit
  obtain ⟨a,v,_⟩ := ap_total w x x
  have pos : ¬ IntrinsicSum Q e a o :=
    fun s => am_one_live w (ro_proper w (ro_unit w).1 (ro_diag w v) s).1
  refine ap_compat w v am_refl am_refl ?_
  rcases hit with xx|⟨n,xn,nx⟩
  · have ae := (ap_contact v).mp xx
    rcases split with ee|ce
    · exact rw_touch g v.1 am_unit ae ee
    have ca := rw_touch g (an_axis w ec).1 v.1 ce ae
    exact (pos ((ag_rows w am_refl ca am_refl).mp ec)).elim
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have nb := ap_linear w v ((an_left w ec).mpr xn) ((an_left w ec).mpr ab)
  have be := (ap_contact nb).mp nx
  rcases split with ee|ce
  · have r := rw_touch g nb.1 am_unit be ee
    exact (pos ((ag_rows w r am_refl am_refl).mp ba)).elim
  have bc := rw_touch g nb.1 (an_axis w ec).1 be ce
  exact an_unique w ((ag_rows w bc am_refl am_refl).mp ba) (an_swap w ec)

/-- Every admissible mark has length one in the arithmetic of the
    first mark. Neither the transverse labels nor the shifts need agree. -/
theorem un_norm (w : rw_marked Q e o f M D P) : rw_at Q a → ap_value Q e o a a e := by
  rintro ⟨u,_,_,_,_,p⟩
  obtain ⟨n,an,_⟩ := (an_group p).inverse a
  have uo := (am_is_zero w).mp (ra_origin p)
  exact (un_level w).mpr ((an_contact p an).imp id
    (fun na => ⟨n,(ag_rows w am_refl am_refl uo).mp an,na⟩))

end

/-! ## UnitOrbit -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l m x y w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B P V : X → X → Prop}
variable {p r s n : X}

/-- Any unit vector can take the place of the mark under a symmetry
    of all contacts. First turn it onto the axis. Then the paired motion
    carrying e to that row agrees with its partner at e, hence everywhere. -/
theorem un_orbit (w : rw_marked Q e o f M D P) (h : ap_value Q e o x x e) :
    ∃ V, Bridge Q Q V ∧ V e x := by
  obtain ⟨a,V,v,xa,ra⟩ := rs_turns w (ra_origin w) x
  have na : ¬ SameRow Q a o := by
    intro ao
    have ox := (v.origin xa).mpr ((am_is_zero w).mpr ao)
    exact am_one_live w (ap_unique w h (ap_null w ox x))
  obtain ⟨A,B,p,ea⟩ := (ra_axis w ra).resolve_left na
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have touch {t} (ta : Q t a) (tb : Q t b) : SameRow Q a b :=
    rw_touch w.2.2.2.2.2.2.2 ra (p.2.1.aligned eb) (w.1 _ _ ta) (w.1 _ _ tb)
  have ab : SameRow Q a b := by
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    rcases an_contact w en with ee|ne
    · have xx := (h.2 am_one_left).mpr ee
      exact touch ((v.edge xa xa).mp xx) ((p.2.2 ea eb).mp ee)
    obtain ⟨y,xy,_⟩ := (an_group w).inverse x
    obtain ⟨u,yu⟩ := v.left y
    obtain ⟨t,nt⟩ := p.1.1 n
    have yx := w.1 _ _ ((h.2 ((an_left w en).mpr xy)).mpr (w.1 _ _ ne))
    have tu := an_unique w ((an_right w en ra).mp (am_of p ea nt)) (an_bridge w v xy xa yu)
    exact touch ((tu a).mpr ((v.edge yu xa).mp yx)) ((p.2.2 nt eb).mp ne)
  have agree := (rw_faithful w p (sc_swap w.1 p) ea eb ab).1
  refine ⟨fun i j => ∃ k, A i k ∧ V j k,⟨?_,?_,?_⟩,a,ea,xa⟩
  · intro i
    obtain ⟨k,ik⟩ := p.1.1 i
    obtain ⟨j,jk⟩ := v.right k
    exact ⟨j,k,ik,jk⟩
  · intro j
    obtain ⟨k,jk⟩ := v.left j
    obtain ⟨i,ik⟩ := p.1.2.1 k
    exact ⟨i,k,ik,jk⟩
  rintro i j r s ⟨k,ik,rk⟩ ⟨l,jl,sl⟩
  obtain ⟨m,jm⟩ := p.2.1.1 j
  exact (p.2.2 ik jm).trans ((rw_column w.1 (agree j j l m jl jm am_refl)).symm.trans
    (v.edge rk sl).symm)

end

/-! ## UnitMeasure -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o h x w v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P : X → X → Prop}
open Concise.ContactInput

theorem un_mark_norm (w : rw_marked Q e o f M D P) :
    rw_at Q x ↔ ap_value Q e o x x e := by
  refine ⟨un_norm w,?_⟩
  intro h
  obtain ⟨_,v,ex⟩ := un_orbit w h
  exact rw_transfer v ex ⟨_,_,_,_,_,w⟩

end

/-! ## UnitReturn -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {x w : X}
variable {L : X → X → X → Prop}
variable {s : X}
open Concise.ContactInput

/-- A normalized mark is precisely a mark supporting the two tables. -/
theorem un_support : rw_at Q x ↔ ∃ K L, rax_solution Q x K L := by
  constructor
  · rintro ⟨_,_,_,_,_,w⟩
    exact ⟨_,_,rax_solution_iff.mpr (au_build w)⟩
  rintro ⟨_,_,s⟩
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨_,_,_,_,_,w⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
