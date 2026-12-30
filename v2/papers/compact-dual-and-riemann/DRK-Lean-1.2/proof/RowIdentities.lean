import ReconstructTables

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## Witness -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- A symmetry of the contact relation taking every point to a
    direction with no contacts along the original radial line. -/
def hs_perp_motion (Q R : X → X → Prop) :=
  Bridge Q Q R ∧ ∀ x u, R x u → ∀ y, Aligned Q y x → ¬ Q y u

/-- Any class containing the mark and stable under crossing a pair in
    either direction covers the live axis. The split retains explicit
    evidence of blankness in the other case. -/
def hs_axis_closure (Q : X → X → Prop) (e : X) :=
  ∀ S : X → Prop, S e →
    (∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y) →
      ∀ a, Aligned Q e a → Origin Q a ∨ S a

/-- A simultaneous test on one contact relation. The turn and slide
    share the same frame. No scalar operation, repeated motion or separating pair is supplied. -/
def hs_frame_base (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (Q e e ∨ ∃ n, N n o ∧ Q n e) ∧
  hs_perp_motion Q R ∧ R f e ∧ Slide Q f N ∧ N o e ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a

/-- Keep the geometric frame and the reachability test distinct. -/
def hs_frame_input (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  hs_frame_base Q e o f R N ∧ hs_axis_closure Q e

/-- Both sections through a position come from the original incidence.
    No pair on one radial line can be occupied. Neither an axis nor
    the value of a nonzero comparison is specified. -/
def hs_sections (Q R : X → X → Prop) :=
  (∀ y, ∃ t, ∀ x, R x y ↔ Q x t) ∧
  (∀ x, ∃ t, ∀ y, R x y ↔ Q y t) ∧
  ∀ x y, Aligned Q x y → ¬ R x y

/-- The order of two paired motions is invisible in every row.
    Both the geometric frame and the original start test supply this fact. -/
def hs_pair_order (Q : X → X → Prop) :=
  ∀ {H G A B : X → X → Prop} {x a b c d : X},
    sc_pair Q H G → sc_pair Q A B → H x a → A a b → A x c → H c d → SameRow Q b d

/-- Pull Q through a perpendicular symmetry in one slot. A single
    contact witnesses nonemptiness, without any marked chart. -/
theorem hs_alt_sections (sym : ∀ x y, Q x y → Q y x) (hit : Q e k) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  let S := fun x y => ∃ v, R y v ∧ Q x v
  have col : ∀ {y v}, R y v → ∀ x, S x y ↔ Q x v := by
    intro y v yv x
    obtain ⟨a,ax⟩ := h.1.right x
    exact ⟨fun ⟨b,yb,xb⟩ => (h.1.edge ax yv).mp ((h.1.edge ax yb).mpr xb),
      fun xv => ⟨v,yv,xv⟩⟩
  have row : ∀ {x u}, R x u → ∀ y, S u y ↔ Q x y := by
    intro x u xu y
    obtain ⟨v,yv⟩ := h.1.left y
    exact (col yv u).trans (h.1.edge xu yv).symm
  refine ⟨S,⟨?_,?_,?_⟩,?_,col,row⟩
  · intro y
    obtain ⟨v,yv⟩ := h.1.left y
    exact ⟨v,col yv⟩
  · intro u
    obtain ⟨x,xu⟩ := h.1.right u
    exact ⟨x,fun y => (row xu y).trans ⟨sym x y,sym y x⟩⟩
  · rintro x y line ⟨v,yv,xv⟩
    exact h.2 y v yv x line xv
  obtain ⟨u,eu⟩ := h.1.left e
  exact ⟨u,k,(row eu k).mpr hit⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- One use of closure supplies axis transitivity, before the argument
    that all paired motions commute. -/
theorem hs_closure_axes (zero : Origin Q o) (sym : ∀ x y, Q x y → Q y x)
    (all : hs_axis_closure Q e) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a := by
  let S := fun x => ∃ H G, sc_pair Q H G ∧ H e x
  have init : S e := ⟨_,_,sc_refl Q,rfl⟩
  have step : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y := by
    rintro H G h x z y ⟨A,B,p,ex⟩ xz (zy|yz)
    · exact ⟨_,_,sc_join (sc_join p h) (sc_swap sym h),z,⟨x,ex,xz⟩,zy⟩
    exact ⟨_,_,sc_join (sc_join p h) (rb_shift_back (sc_swap sym h)),z,⟨x,ex,xz⟩,yz⟩
  rcases all S init step a al with blank|⟨H,G,h,ea⟩
  · exact .inl (fun t => ⟨fun q => (zero t q).elim,fun q => (blank t q).elim⟩)
  exact .inr ⟨H,G,pmv_of h,ea⟩

/-- Change a partner to a relation with the same output rows. -/
theorem hs_replace_partner (sym : ∀ x y, Q x y → Q y x)
    (p : sc_pair Q A B) (q : sc_pair Q H G)
    (same : ∀ {x u v}, B x u → H x v → SameRow Q u v) : sc_pair Q A H := by
  refine ⟨p.1,q.1,?_⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := p.2.1.1 y
  exact (p.2.2 xu yw).trans (rw_column sym (same yw yv))

/-- Enlarge a common motion on both legs without changing its readings. -/
theorem hs_expand_common (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q D D) :
    ∃ C, sc_pair Q C C ∧ ∀ x y z, D x y → SameRow Q y z → C x z := by
  obtain ⟨C,p,sat⟩ := ge_saturate m
  exact ⟨C,hs_replace_partner sym p p
    (fun xy xz => sc_row p (sat _ _ _ xy (fun _ => Iff.rfl)) xz),sat⟩

/-- The forward crossing acts identically on the two contact slots. -/
theorem hs_cross_common (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) : sc_pair Q (Chain H G) (Chain H G) := by
  have p := sc_join h (sc_swap sym h)
  refine hs_replace_partner sym p p ?_
  rintro x u v ⟨a,xa,au⟩ ⟨b,xb,bv⟩
  exact comm (sc_swap sym h) h xa au xb bv

/-- The backward crossing acts by inverse motions on the two slots.
    Reversal also interchanges the order of the two arrows. -/
theorem hs_cross_inverse (sym : ∀ x y, Q x y → Q y x) (h : sc_pair Q H G) :
    sc_pair Q (Chain H (fun x y => G y x)) (fun x y => Chain H (fun i j => G j i) y x) := by
  have p := sc_join h (rb_shift_back (sc_swap sym h))
  refine ⟨p.1,(rb_shift_back p).1,?_⟩
  rintro x y u v xu ⟨z,vz,yz⟩
  exact p.2.2 xu ⟨z,yz,vz⟩

/-- The inverse-partner property is closed under composition when
    the paired motions commute on rows. -/
theorem hs_compose_inverse (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (p : sc_pair Q A (fun x y => A y x)) (q : sc_pair Q B (fun x y => B y x)) :
    sc_pair Q (Chain A B) (fun x y => Chain A B y x) := by
  have m := sc_join p q
  refine hs_replace_partner sym m (rb_shift_back m) ?_
  rintro x u v ⟨a,ax,ua⟩ ⟨b,vb,bx⟩
  exact comm
    (rb_shift_back p) (rb_shift_back q) ax ua bx vb

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- The second use of closure factors every nonblank axial position
    into one inverse-partner motion and one common motion. -/
theorem hs_cross_factor (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (all : hs_axis_closure Q e) (ea : Aligned Q e a) (na : ¬ Origin Q a) :
    ∃ A D r, sc_pair Q A (fun x y => A y x) ∧ sc_pair Q D D ∧ A e r ∧ D r a := by
  let S := fun x => ∃ A D r, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧ A e r ∧ D r x
  have idpair : sc_pair Q Eq (fun x y => y = x) := by
    refine hs_replace_partner sym (sc_refl Q) (rb_shift_back (sc_refl Q)) ?_
    intro x u v xu vx
    cases xu
    cases vx
    exact fun _ => Iff.rfl
  have init : S e := ⟨Eq,Eq,e,idpair,sc_refl Q,rfl,rfl⟩
  refine (all S init ?_ a ea).resolve_left na
  rintro H G h x z y ⟨A,D,r,p,d,er,rx⟩ xz (zy|yz)
  · have c := hs_cross_common sym comm h
    exact ⟨A,_,r,p,sc_join d c,er,x,rx,z,xz,zy⟩
  have t := hs_cross_inverse sym h
  have u := hs_compose_inverse sym comm p t
  obtain ⟨b,rb⟩ := t.1.1 r
  obtain ⟨v,bv⟩ := d.1.1 b
  have vy : SameRow Q v y := comm t d rb bv rx ⟨z,xz,yz⟩
  obtain ⟨C,c,sat⟩ := hs_expand_common sym d
  exact ⟨_,C,b,u,c,⟨r,er,rb⟩,sat _ _ _ bv vy⟩

/-- A factorization at the mark controls both legs everywhere.
    The first legs agree on outputs and the partners agree on inputs. -/
theorem hs_pair_faithful (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (p : sc_pair Q H G) (q : sc_pair Q A B) (ha : H e a) (aa : A e a) :
    (∀ {x u v}, H x u → A x v → SameRow Q u v) ∧
    (∀ {x y z}, G x z → B y z → SameRow Q x y) := by
  have both := pmv_of (sc_join p (rb_shift_back q))
  have ee : Chain H (fun i j => A j i) e e := ⟨a,ha,aa⟩
  constructor
  · intro x u v xu xv
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed (x := x) (z := t) sym axes off both ee ⟨u,xu,tu⟩
    exact rw_pair_congr q tu xv (fun k => (xt k).symm)
  intro x y z xz yz
  exact rw_motion_other sym axes off both ee
    (show Chain G (fun i j => B j i) x y from ⟨z,xz,yz⟩)

/-- In the factorization H = D after A, the partner acts by D after
    the inverse of A. Forward crossing cancels A and backward crossing
    cancels D. The two resulting square laws hold on all input rows. -/
theorem hs_cross_squares (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (all : hs_axis_closure Q e) (ne : ¬ Origin Q e) (h : sc_pair Q H G) :
    ∃ A D, sc_pair Q A (fun i j => A j i) ∧ sc_pair Q D D ∧
      (∀ x z y, H x z → G z y → ∀ b v, D x b → D b v → SameRow Q v y) ∧
      (∀ x z y, H x z → G y z → ∀ b v, A x b → A b v → SameRow Q v y) := by
  obtain ⟨a,ea⟩ := h.1.1 e
  have al := (h.1.2.2 ea e).mp (rw_align (.inl rfl))
  obtain ⟨A,D,r,p,d,er,ra⟩ := hs_cross_factor sym comm all al
    (fun blank => ne ((sc_origin h ea).mpr blank))
  have m := sc_join p d
  have eq := hs_pair_faithful sym axes off h m ea ⟨r,er,ra⟩
  refine ⟨A,D,p,d,?_,?_⟩
  · intro x z y xz zy b v xb bv
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨w,uw⟩ := d.1.1 u
    obtain ⟨q,bq⟩ := p.1.1 b
    have zw := eq.1 xz (show Chain A D x w from ⟨u,xu,uw⟩)
    have wq := comm p d xu uw xb bq
    obtain ⟨l,ly⟩ := m.2.1.2.1 y
    have zl := eq.2 zy ly
    have ql : SameRow Q q l := fun k => ((zw k).trans (wq k)).symm.trans (zl k)
    exact rw_pair_congr (sc_swap sym m)
      (show Chain (fun i j => A j i) D q v from ⟨b,bq,bv⟩) ly ql
  intro x z y xz yz b v xb bv
  obtain ⟨w,bw⟩ := d.1.1 b
  have zw := eq.1 xz (show Chain A D x w from ⟨b,xb,bw⟩)
  obtain ⟨l,lz⟩ := m.2.1.2.1 z
  have yl := eq.2 yz lz
  have lv := (ge_rows (sc_swap sym m) lz
    (show Chain (fun i j => A j i) D v w from ⟨b,bv,bw⟩)).mpr zw
  exact fun k => ((yl k).trans (lv k)).symm

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {c' d' : X}

/-- Represent the alternating functional of a fixed point by a contact
    direction. The direction is the conjugate of the second coordinate
    along e minus the conjugate of the first along f. -/
theorem hs_section_direction (w : rw_marked Q e o f M D P) (y : X) :
    ∃ j, ∀ {x z}, wa Q e f o x y z → ap_value Q e o x j z := by
  have g := an_group w
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨d,yd,_⟩ := ap_total w y f
  obtain ⟨i,ri,_,ic,_⟩ := am_star_total w yc.1
  obtain ⟨l,rl,_,ld,_⟩ := am_star_total w yd.1
  obtain ⟨u,if',_⟩ := am_total w ri f
  obtain ⟨j,uj⟩ := g.reversible.onto u l
  refine ⟨j,?_⟩
  rintro x z ⟨a,b,c',d',p,q,xe,xf,ye,yf,ad,bc,zq⟩
  have xk := ah_right w xe (am_star_move w ld am_refl (ap_unique w yd yf))
    (am_one_right w rl) ad
  have xu := ah_right w xf (am_star_move w ic am_refl (ap_unique w yc ye)) if' bc
  obtain ⟨r,xj,_⟩ := ap_total w x j
  obtain ⟨m,qr⟩ := g.reversible.toProbeSum.total q r
  have mp := ap_unique w (ah_add_right w xu xj uj qr) xk
  exact ap_compat w xj am_refl am_refl (g.cancel qr (an_swap w zq) mp)

theorem hs_section_reverse (w : rw_marked Q e o f M D P) (x : X) :
    ∃ i, ∀ {y a}, wa Q e f o x y a → ap_value Q e o y i a := by
  have g := an_group w
  obtain ⟨j,h⟩ := hs_section_direction w x
  obtain ⟨i,ji,_⟩ := g.inverse j
  refine ⟨i,?_⟩
  intro y a area
  obtain ⟨b,ab,_⟩ := g.inverse a
  have yj := h (wa_flip w area ab)
  obtain ⟨c,yi,_⟩ := ap_total w y i
  obtain ⟨m,bc⟩ := g.reversible.toProbeSum.total b c
  have mo := ap_unique w (ah_add_right w yj yi ji bc) (ap_null w g.origin y)
  exact ap_compat w yi am_refl am_refl (g.cancel bc (an_swap w ab) mo)

/-- The converse to the scalar description. A contact of the area
    with any scalar can be represented on both sides by contact rows. -/
theorem hs_section_realize (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t)) :
    hs_sections Q R := by
  have col : ∀ y, ∃ j, ∀ x, R x y ↔ Q x j := by
    intro y
    obtain ⟨i,h⟩ := hs_section_direction w y
    obtain ⟨j,m,_⟩ := am_total w rt i
    refine ⟨j,?_⟩
    intro x
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  have row : ∀ x, ∃ i, ∀ y, R x y ↔ Q y i := by
    intro x
    obtain ⟨j,h⟩ := hs_section_reverse w x
    obtain ⟨i,m,_⟩ := am_total w rt j
    refine ⟨i,?_⟩
    intro y
    obtain ⟨a,p⟩ := wa_total w x y
    exact (read p).trans ((h p).2 m).symm
  refine ⟨col,row,?_⟩
  intro x y line h
  obtain ⟨j,xj⟩ := col y
  obtain ⟨i,yi⟩ := row x
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => z j ((xj x).mp h))
    (fun z => z i ((yi y).mp h)) line
  obtain ⟨a,ea⟩ := p.1.1 e
  have mul : am_mul Q e o a x y := am_of p ea xy
  have zero := raq_scale_two w (wa_self w x) mul (am_zero_right w (ad_axis w mul))
  exact ra_origin w t ((read zero).mp h)

theorem hs_section_family (w : rw_marked Q e o f M D P) (rt : Aligned Q e t) :
    ∃ R, hs_sections Q R ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  let R := fun x y => ∃ a, wa Q e f o x y a ∧ Q a t
  have read : ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
    intro x y a p
    exact ⟨fun ⟨b,q,h⟩ => (wa_unique w q p t).mp h,fun h => ⟨a,p,h⟩⟩
  exact ⟨R,hs_section_realize w rt read,read⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool}

/-- If u represents the oriented functional at x, then the oriented
    functional of u in the first position is the pairing against x. -/
theorem hs_section_dual (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r) (y : X) :
    ∃ m, wa Q e f o u y m ∧ ap_value Q e o y x m := by
  have g := an_group w
  obtain ⟨a,b,i,ra,rb,bf,ai⟩ := av_coordinates w x
  obtain ⟨c,d,l,rc,rd,df,cl⟩ := av_coordinates w y
  obtain ⟨xe,xf⟩ := ap_coordinates w ai bf ra
  obtain ⟨ye,yf⟩ := ap_coordinates w cl df rc
  obtain ⟨p,rp,ap,_⟩ := am_star_total w ra
  obtain ⟨q,rq,bq,_⟩ := am_star_total w rb
  obtain ⟨n,an,_⟩ := g.inverse a
  obtain ⟨r,pr,_⟩ := g.inverse p
  have nr := hs_sign_star w (sign := false) ap an pr
  have ue := ap_swap w (j (wa_second w xf)) bq
  have uf := ap_swap w (j (wa_flip w (wa_first w xe) an)) nr
  obtain ⟨s,cs,_⟩ := am_total w rc p
  obtain ⟨t,dt,_⟩ := am_total w rd q
  obtain ⟨k,ck,_⟩ := am_total w rc r
  obtain ⟨m,st⟩ := g.reversible.toProbeSum.total s t
  obtain ⟨v,mk⟩ := g.reversible.toProbeSum.total m k
  have sk := ag_distrib w pr cs ck (am_zero_right w rc)
  have vt := g.assoc (an_swap w st) sk mk (g.reversible.toProbeSum.zero g.origin t).2
  exact ⟨m,⟨q,r,c,d,t,k,ue,uf,ye,yf,ah_reverse w rq dt,ah_reverse w uf.1 ck,
    (ag_rows w am_refl am_refl vt).mp mk⟩,ap_formula w cl df ai bf ap bq cs dt st⟩

/-- The representing motion is a quarter turn on point rows.
    This uses the alternating functional in both orders. -/
theorem hs_section_twice (w : rw_marked Q e o f M D P)
    (j : ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r)
    (p : ∀ {k r}, wa Q e f o k u r → ap_value Q e o k v r) :
    IntrinsicSum Q x v o := by
  have g := an_group w
  obtain ⟨s,xv⟩ := g.reversible.toProbeSum.total x v
  have blank : Origin Q s := by
    intro k sk
    obtain ⟨a,h,kx⟩ := hs_section_dual w j k
    obtain ⟨b,ab,_⟩ := g.inverse a
    have ko := ah_add_right w kx (p (wa_flip w h ab)) xv ab
    exact g.origin e ((ap_contact ko).mp (w.1 _ _ sk))
  exact (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp xv

/-- Existence of an orthogonal contact symmetry. The reversal of the
    pairing and the square of the motion are conclusions. -/
theorem hs_perp_exists (w : rw_marked Q e o f M D P) :
    ∃ R, hs_perp_motion Q R ∧
      (∀ {x u v}, R x u → R u v → IntrinsicSum Q x v o) ∧
      ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  let J := fun x u => ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r
  have all : ∀ x, ∃ u, J x u := hs_section_direction w
  have twice : ∀ {x u v}, J x u → J u v → IntrinsicSum Q x v o :=
    fun h p => hs_section_twice w h p
  have onto : ∀ v, ∃ u, J u v := by
    intro v
    obtain ⟨x,vx,_⟩ := (an_group w).inverse v
    obtain ⟨u,xu⟩ := all x
    obtain ⟨t,ut⟩ := all u
    have tv := an_unique w (twice xu ut) (an_swap w vx)
    exact ⟨u,fun h => ap_compat w (ut h) am_refl tv am_refl⟩
  have flip : ∀ {x y u v}, J x u → J y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
    intro x y u v xu yv a
    obtain ⟨b,h,xy⟩ := hs_section_dual w yv x
    have vu := xu h
    exact ⟨fun p => ap_compat w vu am_refl am_refl (ap_unique w xy p),
      fun p => ap_compat w xy am_refl am_refl (ap_unique w vu p)⟩
  refine ⟨J,⟨⟨all,onto,?_⟩,?_⟩,twice,flip⟩
  · intro x y u v xu yv
    obtain ⟨a,p,_⟩ := ap_total w x y
    exact (ap_contact p).trans ((ap_contact ((flip xu yv a).mp p)).symm.trans
      ⟨w.1 v u,w.1 u v⟩)
  intro x u xu y line yu
  obtain ⟨R,s,read⟩ := hs_section_family w am_unit
  obtain ⟨a,h⟩ := wa_total w y x
  exact s.2.2 y x line ((read h).mpr ((ap_contact (xu h)).mp yu))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

theorem hs_section_step (w : rw_marked Q e o f M D P)
    (sec : ∃ t, ∀ a, S a y ↔ Q a t)
    (miss : ∀ a, Radial Q y a → ¬ S a y) (step : ev_step Q x y u) (h : S x y) :
    S u y := by
  obtain ⟨t,p⟩ := sec
  have xt := (p x).mp h
  have quiet : sx_quiet Q y t := fun a r ta => miss a r ((p a).mpr (w.1 _ _ ta))
  have tq := rsl_reverse w (fun z => z x (w.1 _ _ xt)) quiet
  exact (p u).mpr ((step t tq t (.inl rfl)).mp xt)

/-- Both elementary invariances follow from the incidences in the slices. -/
theorem hs_section_test (w : rw_marked Q e o f M D P) (s : hs_sections Q R) : ev_test Q R := by
  refine ⟨?_,?_,fun x _ h => (s.2.2 x x am_unit h).elim⟩
  · intro x y u step h
    refine hs_section_step w (S := R) (s.1 y) ?_ step h
    intro a r
    have back : Radial Q a y := by
      rcases r with eq|none
      · exact .inl eq.symm
      exact .inr (fun ⟨k,ak,yk⟩ => none ⟨k,yk,ak⟩)
    exact s.2.2 a y (rw_align back)
  intro x y v step h
  exact hs_section_step w (S := fun i j => R j i) (s.2.1 x)
    (fun a r => s.2.2 x a (rw_align r)) step h

/-- In a marked frame an entire admissible predicate is read by a
    single contact on the scalar line. This includes the empty predicate. -/
theorem hs_section_scalar (w : rw_marked Q e o f M D P) (s : hs_sections Q R) :
    ∃ t, Aligned Q e t ∧ ∀ {x y a}, wa Q e f o x y a → (R x y ↔ Q a t) := by
  obtain ⟨u,col⟩ := s.1 f
  obtain ⟨t,h,_⟩ := ap_total w u e
  refine ⟨t,h.1,?_⟩
  intro x y a area
  have sym (i j : X) : Q i j ↔ Q j i := ⟨w.1 i j,w.1 j i⟩
  have point := h.2 (am_one_right w (wa_aligned w area))
  have pivot := rsh_normal w area ((raq_tests w).mp (hs_section_test w s))
  exact pivot.trans ((col a).trans ((sym a u).trans (point.trans (sym t a))))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

/-- Pull the second input of the original contact predicate through
    the motion. Surjectivity and contact preservation recover the other
    sections, including for relations with several names per image. -/
theorem hs_motion_sections (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  rcases ag_classify w e with blank|⟨k,ek⟩
  · exact (am_one_live w ((am_is_zero w).mp blank)).elim
  exact hs_alt_sections w.1 ek h

/-- The square of every such symmetry is negation on rows. -/
theorem hs_motion_twice (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (uv : R u v) : IntrinsicSum Q x v o := by
  obtain ⟨S,s,_,col,row⟩ := hs_motion_sections w h
  obtain ⟨_,_,read⟩ := hs_section_scalar w s
  obtain ⟨z,xz,_⟩ := (an_group w).inverse x
  have zv : SameRow Q z v := by
    intro k
    obtain ⟨l,kl,_⟩ := (an_group w).inverse k
    obtain ⟨a,p,_⟩ := ap_total w z k
    have same := (ap_contact p).trans (ap_contact (hs_two_negatives w (an_swap w xz) kl p)).symm
    obtain ⟨b,g⟩ := wa_total w k u
    obtain ⟨c,bc,_⟩ := (an_group w).inverse b
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have q := raq_scale_two w (wa_flip w g bc) ((an_left w en).mpr kl)
      ((an_left w en).mpr (an_swap w bc))
    have back := (read q).trans (read g).symm
    exact same.trans ((row xu l).symm.trans (back.trans
      ((col uv k).trans ⟨w.1 k v,w.1 v k⟩)))
  exact (ag_rows w am_refl zv am_refl).mp xz

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Perpendicularity extends from the image to its entire line. -/
theorem hs_perp_line (rot : hs_perp_motion Q R) (xp : R x p)
    (pt : Aligned Q p t) : ¬ Q x t := by
  obtain ⟨u,ut⟩ := rot.1.right t
  exact rot.2 u t ut x ((ir_aligned rot.1 xp ut).mpr pt)

theorem hs_read_aligned (sym : ∀ x y, Q x y → Q y x)
    (h : Same Q f z y) (fi : Aligned Q f i) : Q i z ↔ Q i y := by
  obtain ⟨t,ft,ti⟩ := fi
  have eq : Q z i ↔ Q y i :=
    (rw_column sym ti).symm.trans ((h t ft).trans (rw_column sym ti))
  exact ⟨fun a => sym _ _ (eq.mp (sym _ _ a)),fun a => sym _ _ (eq.mpr (sym _ _ a))⟩

/-- An actual contact supplies the nonempty test needed for comparison. -/
theorem hs_parallel_read (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q N) (xu : N x u) (yv : N y v)
    (s : Same Q k x y) : Q u k ↔ Q v k := by
  have live (h : ¬ Origin Q k) : Q u k ↔ Q v k :=
    (m.compare h xu yv).mp s k (.inl rfl)
  exact ⟨fun h => (live (fun z => z _ (sym _ _ h))).mp h,
    fun h => (live (fun z => z _ (sym _ _ h))).mpr h⟩

/-- Compare the two ends of the slide through the origin. The intermediate
    point z is a preimage of y. No uniqueness of representatives is used. -/
theorem hs_slide_swap (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (nk : R n k) :
    Q a v ↔ Q b k := by
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  obtain ⟨p,zp⟩ := rot.1.left z
  obtain ⟨i,ia⟩ := rot.1.right a
  obtain ⟨j,jb⟩ := rot.1.right b
  obtain ⟨c,cp⟩ := h.2.1.2.1 p
  have fi := (ir_aligned rot.1 fe ia).mpr ((h.1.2.2 ea e).mp (rw_align (.inl rfl)))
  have first : Q a v ↔ Q a p := (rot.1.edge ia yv).symm.trans
    ((hs_read_aligned sym (slide.along zy) fi).symm.trans (rot.1.edge ia zp))
  have oz : Same Q c o z := by
    intro t ct
    have pt := total_aligned_flip ((h.2.1.2.2 cp t).mp (total_aligned_flip (rw_align ct)))
    exact ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot zp pt q).elim⟩
  have middle : Q a p ↔ Q b p := (h.2.2 ea cp).symm.trans
    ((hs_parallel_read sym slide.toParallel oe zy oz).trans (h.2.2 yb cp))
  have yo : Same Q j y o := by
    intro t jt
    obtain ⟨d,td⟩ := rot.1.left t
    have bd := (ir_aligned rot.1 jb td).mp (rw_align jt)
    have dy := (h.1.2.2 yb d).mpr (total_aligned_flip bd)
    exact ⟨fun q => (rot.2 y v yv d dy ((rot.1.edge td yv).mp (sym _ _ q))).elim,
      fun q => (zero t q).elim⟩
  have zn : Q z j ↔ Q n j :=
    hs_parallel_read sym (parallel_reverse slide.toParallel) zy no yo
  have last : Q j z ↔ Q j n :=
    ⟨fun q => sym _ _ (zn.mp (sym _ _ q)),fun q => sym _ _ (zn.mpr (sym _ _ q))⟩
  exact first.trans (middle.trans ((rot.1.edge jb zp).symm.trans
    (last.trans (rot.1.edge jb nk))))

/-- The identity pair removes the unknown preimage of the origin. -/
theorem hs_slide_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) (yv : R y v) (bt : R b t) :
    Q a v ↔ Q e t := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨k,nk⟩ := rot.1.left n
  exact (hs_slide_swap sym rot fe zero slide oe no h ea yb yv nk).trans
    (hs_slide_swap sym rot fe zero slide oe no (sc_refl Q) rfl rfl bt nk).symm

/-- The slide predecessor and a point sent to f by R have the same
    row. This is the identity case of the two-ended comparison. -/
theorem hs_slide_preimage (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (no : N n o) (zf : R z f) : SameRow Q z n := by
  obtain ⟨k,nk⟩ := rot.1.left n
  have fk : SameRow Q f k := by
    intro y
    obtain ⟨v,yv⟩ := rot.1.left y
    exact (rot.1.edge fe yv).trans ((hs_slide_swap sym rot fe zero slide oe no
      (sc_refl Q) rfl rfl yv nk).trans ⟨sym _ _,sym _ _⟩)
  intro y
  obtain ⟨v,yv⟩ := rot.1.left y
  exact (rot.1.edge zf yv).trans ((fk v).trans (rot.1.edge nk yv).symm)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Transport of the inverse partner through the perpendicular motion.
    This calculation uses the two contact laws alone. -/
theorem hs_partner_read (sym : ∀ x y, Q x y → Q y x) (rot : hs_perp_motion Q R)
    (h : sc_pair Q H G) (xb : ir_push R (fun i j => G j i) x b)
    (yu : H y u) (yv : R y v) (ut : R u t) : Q b v ↔ Q x t := by
  obtain ⟨i,j,ix,jb,ji⟩ := xb
  exact (rot.1.edge jb yv).symm.trans (((sc_swap sym h).2.2 ji yu).trans (rot.1.edge ix ut))

/-- Agreement at e determines all rows. Only the axis and the existence
    of an outside point in the negative sense are used for faithfulness. -/
theorem hs_pencil_balance (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (xa : H x a) (yu : H y u) (yv : R y v) (ut : R u t) :
    Q a v ↔ Q x t := by
  have other := ir_pair rot.1 (rb_shift_back (sc_swap sym h))
  obtain ⟨i,ei⟩ := h.1.1 e
  obtain ⟨j,ej⟩ := other.1.1 e
  have ij : SameRow Q i j := by
    intro k
    obtain ⟨l,lk⟩ := rot.1.right k
    obtain ⟨m,lm⟩ := h.1.1 l
    obtain ⟨n,mn⟩ := rot.1.left m
    exact (hs_slide_balance sym rot fe zero slide oe h ei lm lk mn).trans
      (hs_partner_read sym rot h ej lm lk mn).symm
  obtain ⟨C,p,sat⟩ := ge_saturate h
  obtain ⟨z,za⟩ := other.1.2.1 a
  have fixed := pmv_of (sc_join p (rb_shift_back other))
  have xz := rw_motion_fixed (x := x) (z := z) sym axes off fixed
    ⟨j,sat _ _ _ ei ij,ej⟩ ⟨a,sat _ _ _ xa (fun _ => Iff.rfl),za⟩
  exact (hs_partner_read sym rot h za yu yv ut).trans (xz t).symm

/-- Move the composite across the comparison once, then move its two
    factors separately. The opposite orders agree on every test. -/
theorem hs_pencil_commute (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (m : sc_pair Q A B)
    (xa : H x a) (ab : A a b) (xc : A x c) (cd : H c d) :
    SameRow Q b d := by
  intro k
  obtain ⟨y,yk⟩ := rot.1.right k
  obtain ⟨p,yp⟩ := h.1.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  obtain ⟨i,pi⟩ := m.1.1 p
  obtain ⟨j,ij⟩ := rot.1.left i
  have both : Q b k ↔ Q x j := hs_pencil_balance sym rot fe zero slide oe axes off
    (sc_join h m) ⟨a,xa,ab⟩ ⟨p,yp,pi⟩ yk ij
  have left := hs_pencil_balance sym rot fe zero slide oe axes off h cd yp yk pq
  have right := hs_pencil_balance sym rot fe zero slide oe axes off m xc pi pq ij
  exact both.trans (left.trans right).symm

/-- Give one relation all the output names in each of its rows. The same
    representative works for every pair and every destination. -/
theorem hs_pencil_paths (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q)
    (p : sc_pair Q P T) :
    ∃ U, sc_pair Q U T ∧ (∀ x y, P x y → U x y) ∧
      ∀ A B a, sc_pair Q A B → A e a → op_path U A B e a := by
  obtain ⟨U,pair,sat⟩ := ge_saturate p
  have inc : ∀ x y, P x y → U x y := fun _ _ h => sat _ _ _ h (fun _ => Iff.rfl)
  refine ⟨U,pair,inc,?_⟩
  intro A B a m ea
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  obtain ⟨c,bc⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := m.1.1 c
  obtain ⟨d,da⟩ := m.2.1.2.1 a
  obtain ⟨i,bi⟩ := m.1.1 b
  obtain ⟨j,ij⟩ := m.2.1.1 i
  have ja := comm m (sc_swap sym m)
    bi ij be ea
  have idrow := rw_pair_congr (rb_shift_back (sc_swap sym m)) ij da ja
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,dv⟩ := p.1.1 d
  have uz := comm m p bi iu bc cz
  have uv := rw_pair_congr p iu dv idrow
  exact ⟨b,c,d,z,be,inc _ _ bc,cz,da,sat _ _ _ dv (fun k => (uv k).symm.trans (uz k))⟩

theorem hs_pencil_axes (zero : Origin Q o)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases roots a al with oa|⟨H,J,i,m,ei,ia⟩
  · exact .inl (fun k => ⟨fun h => (zero k h).elim,fun h => (oa k h).elim⟩)
  exact .inr ⟨_,_,pmv_join m m,i,ei,ia⟩

/-- The closed paths in the old grid need no separate input. -/
theorem hs_order_grid (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (zero : Origin Q o)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  obtain ⟨P,T,i,j,p,ei,je,sep⟩ := phase
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨U,pair,inc,paths⟩ := hs_pencil_paths (e := e) sym comm
    (rw_motion_reflect sym axes off p)
  refine ⟨U,⟨T,i,j,pmv_of pair,inc _ _ ei,je,sep⟩,?_⟩
  intro a al
  rcases roots a al with oa|⟨H,J,k,m,ek,ka⟩
  · exact .inl (fun l => ⟨fun h => (oa l h).elim,fun h => (zero l h).elim⟩)
  exact .inr ⟨H,J,k,m,ek,ka,paths _ _ a (rw_motion_reflect sym axes off (pmv_join m m))
    ⟨k,ek,ka⟩⟩

theorem hs_pencil_grid (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y)
    (phase : ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ U, dc_grid Q e o U := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  have comm : hs_pair_order Q := by
    intro H G A B x a b c d h p xa ab xc cd
    exact hs_pencil_commute sym rot fe zero slide oe axes off h p xa ab xc cd
  exact hs_order_grid sym comm zero off phase roots

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- Products of two squares can be expressed as a square. Saturate
    only the final motion so that the destination name is exact. -/
theorem hs_compose_squares (comm : hs_pair_order Q)
    (p : sc_pair Q A B) (h : sc_pair Q H G)
    (ei : A e i) (ix : A i x) (xb : H x b) (bv : H b v) (vy : SameRow Q v y) :
    ∃ U V t, sc_pair Q U V ∧ U e t ∧ U t y := by
  obtain ⟨t,it⟩ := h.1.1 i
  obtain ⟨q,tq⟩ := p.1.1 t
  obtain ⟨w,qw⟩ := h.1.1 q
  have qb := comm h p it tq ix xb
  have wv := rw_pair_congr h qw bv qb
  obtain ⟨U,m,sat⟩ := ge_saturate (sc_join p h)
  exact ⟨U,_,t,m,sat _ _ _ ⟨i,ei,it⟩ (fun _ => Iff.rfl),
    sat _ _ _ ⟨q,tq,qw⟩ (fun k => (wv k).trans (vy k))⟩

/-- The third use of closure is on the class of actual square
    destinations. No length or word of moves is supplied. -/
theorem hs_order_roots (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (comm : hs_pair_order Q)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  let S := fun x => ∃ A B i, sc_pair Q A B ∧ A e i ∧ A i x
  have init : S e := ⟨Eq,Eq,e,sc_refl Q,rfl,rfl⟩
  refine all S init ?_
  rintro H G h x z y ⟨A,B,i,p,ei,ix⟩ xz leg
  obtain ⟨U,D,u,d,forward,backward⟩ :=
    hs_cross_squares sym comm axes off all ne h
  rcases leg with zy|yz
  · obtain ⟨b,xb⟩ := d.1.1 x
    obtain ⟨v,bv⟩ := d.1.1 b
    exact hs_compose_squares comm p d ei ix xb bv
      (forward x z y xz zy b v xb bv)
  obtain ⟨b,xb⟩ := u.1.1 x
  obtain ⟨v,bv⟩ := u.1.1 b
  exact hs_compose_squares comm p u ei ix xb bv
    (backward x z y xz yz b v xb bv)

/-- In the geometric frame, the commutation used above is a consequence
    of the two prescribed motions and the first application of closure. -/
theorem hs_closure_roots (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) (all : hs_axis_closure Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym all al
  refine hs_order_roots sym zero ?_ off ne all
  intro H G A B x a b c d h m xa ab xc cd
  exact hs_pencil_commute sym rot fe zero slide oe axes off h m xa ab xc cd

/-- A double step reaches its endpoint by crossing once each way.
    This direction needs only contact symmetry and the square witnesses. -/
theorem hs_roots_close (sym : ∀ x y, Q x y → Q y x)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a) :
    hs_axis_closure Q e := by
  intro S se stable a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  obtain ⟨b,bi⟩ := h.2.1.2.1 i
  have sb := stable H G h e i b se ei (.inr bi)
  exact .inr (stable G H (sc_swap sym h) b i a sb bi (.inl ia))

/-- Exact strength of the closure clause prior to field recovery. -/
theorem hs_closure_iff (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (off : ¬ ∀ y, Aligned Q e y) (ne : ¬ Origin Q e) :
    hs_axis_closure Q e ↔
      ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a := by
  constructor
  · intro all a al
    rcases hs_closure_roots sym rot fe zero slide oe off ne all a al with blank|⟨H,G,i,h,ei,ia⟩
    · exact .inl blank
    exact .inr ⟨H,G,i,pmv_of h,ei,ia⟩
  intro roots
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  apply hs_roots_close sym
  intro a al
  rcases roots a al with blank|⟨H,G,i,h,ei,ia⟩
  · exact .inl blank
  exact .inr ⟨H,G,i,rw_motion_reflect sym axes off h,ei,ia⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R T : X → X → Prop}

/-- The conjugate of the inverse partner has the same rows as the
    motion. If the two original motions also agree at e after inversion,
    the motion commutes with the perpendicular symmetry on every row. -/
theorem hs_root_commutes (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (ei : H e i) (je : G j e) (ij : SameRow Q i j)
    (xu : H x u) (xv : R x v) (ut : R u t) (vs : H v s) :
    SameRow Q t s := by
  obtain ⟨C,p,sat⟩ := ge_saturate h
  have m := pmv_of (sc_join p (sc_swap sym h))
  intro z
  obtain ⟨a,za⟩ := h.1.1 z
  obtain ⟨b,ab⟩ := h.2.1.1 a
  have zb := rw_motion_fixed (x := z) (z := b) sym axes off m
    ⟨j,sat _ _ _ ei ij,je⟩ ⟨a,sat _ _ _ za (fun _ => Iff.rfl),ab⟩
  have move := hs_pencil_balance sym rot fe zero slide oe axes off h za xu xv ut
  have av : Q a v ↔ Q v a := ⟨sym _ _,sym _ _⟩
  have zt : Q t z ↔ Q z t := ⟨sym _ _,sym _ _⟩
  exact zt.trans (move.symm.trans (av.trans ((h.2.2 vs ab).trans (rw_column sym zb).symm)))

theorem hs_turn_same (g : Bridge Q Q R) (ka : R k a)
    (xu : R x u) (yv : R y v) (s : Same Q k x y) : Same Q a u v := by
  intro t at'
  obtain ⟨l,lt,_,kl⟩ := g.flip.ray ka at'
  exact (g.edge xu lt).symm.trans ((s l kl).trans (g.edge yv lt))

theorem hs_pair_same (sym : ∀ x y, Q x y → Q y x)
    (h : sc_pair Q H G) (xu : H x u) (yv : H y v) (s : Same Q k u v) :
    Same Q k x y := by
  intro t kt
  obtain ⟨l,tl⟩ := h.2.1.1 t
  have kl := (h.2.1.2.2 tl k).mp (rw_align kt)
  have eq := (rw_same sym).mpr s l (rw_line.mpr kl)
  exact (h.2.2 xu tl).trans (eq.trans (h.2.2 yv tl).symm)

/-- A point in contact with any axial representative has a contact
    on its own line. Only contacts at the chosen mark require a turn. -/
theorem hs_contact_on_line (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (xk : Q x k) : ∃ u, Aligned Q x u ∧ Q x u := by
  obtain ⟨A,B,m,ea⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have p := rw_motion_reflect sym axes off m
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  have ye := ((sc_swap sym p).2.2 yx ea).mpr xk
  obtain ⟨a,V,g,ya,al⟩ := turn y ye
  have live := fun z : Origin Q a => (g.origin ya).mpr z e ye
  obtain ⟨U,W,h,eu⟩ := (axes al).resolve_left
    (fun oa => live (fun t q => zero t ((oa t).mpr q)))
  have pair := rw_motion_reflect sym axes off h
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  have at' := total_aligned_flip ((pair.1.2.2 eu t).mp
    (total_aligned_flip ((pair.2.1.2.2 kt e).mp ek)))
  obtain ⟨l,lt⟩ := g.right t
  have yl := (ir_aligned g ya lt).mpr at'
  have hit := (g.edge ya lt).mpr ((pair.2.2 eu kt).mp (sym _ _ ke))
  obtain ⟨u,lu⟩ := p.1.1 l
  have ux := (p.2.1.2.2 yx u).mp (total_aligned_flip ((p.1.2.2 lu y).mp yl))
  exact ⟨u,total_aligned_flip ux,((sc_swap sym p).2.2 yx lu).mp hit⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B G H J N U V : X → X → Prop} {R T : X → X → Prop}

/-- Compare a translated point of the transverse line with any point
    sharing its two readings. Only this one corner needs separation. -/
theorem hs_corner_row (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (fb : H f b) (bx : N b x)
    (ey : Same Q e e y) (by' : Same Q f b y) : SameRow Q x y := by
  obtain ⟨c,cy⟩ := slide.toParallel.onto y
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have oc := (slide.toParallel.compare ne oe cy).mpr ey
  have fc : Aligned Q f c := by
    obtain ⟨l,lc⟩ := rot.1.right c
    have quiet : sx_quiet Q f l := rr_quiet rot.1.flip fe lc
      (fun t et ct => zero t ((oc t et).mpr ct))
    have el := (cover l).resolve_left (fun ⟨t,ft,lt⟩ => quiet t ft lt)
    have dc := (ir_aligned rot.1 ed lc).mp el
    exact total_aligned_flip ((m.1.2.2 df c).mp (total_aligned_flip dc))
  have bc := total_aligned_flip ((h.1.2.2 fb c).mp (total_aligned_flip fc))
  obtain ⟨s,sk⟩ := rot.1.right k
  obtain ⟨t,st⟩ := h.2.1.1 s
  have ft := (h.2.1.2.2 st f).mp ((ir_aligned rot.1 fe sk).mpr ek)
  have bt := (h.2.2 fb st).mp ((rot.1.edge fe sk).mpr (sym _ _ ke))
  have yt := ((rw_same sym).mpr by' t (rw_line.mpr ft)).mp bt
  have ct := ((rw_same sym).mpr (slide.along cy) t (rw_line.mpr ft)).mpr yt
  have row := (rw_line.mpr bc).resolve_right (fun none => none ⟨t,bt,ct⟩)
  exact pmx_row sym (pmx_of slide.toParallel) bx cy row

/-- If H agrees at the mark with the inverse of its partner, it
    commutes with R. On the translated corner this forces H and R
    themselves to agree, contradicting the contact on that line. -/
theorem hs_root_separates (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e) :
    ¬ SameRow Q i j := by
  intro ij
  obtain ⟨b,fb⟩ := h.1.1 f
  obtain ⟨p,bp⟩ := rot.1.left b
  have pi := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij fb fe bp ei
  obtain ⟨r,br⟩ := h.1.1 b
  obtain ⟨s,rs⟩ := rot.1.left r
  obtain ⟨l,pl⟩ := h.1.1 p
  have sl := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij br bp rs pl
  have la := rw_pair_congr h pl ia pi
  have dr : SameRow Q d r := by
    intro t
    obtain ⟨u,tu⟩ := rot.1.left t
    exact (rot.1.edge da tu).trans (((sl u).trans (la u)).symm.trans (rot.1.edge rs tu).symm)
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe ek ke cover ed m df h fb bx ey by'
  have xk := ((rw_same sym).mpr ex k (rw_line.mpr ek)).mp (sym _ _ ke)
  obtain ⟨u,xu,hit⟩ := hs_contact_on_line sym zero axes off ek ke turn xk
  obtain ⟨t,ut,tx⟩ := total_aligned_flip xu
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  exact hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy)) hit

/-- The separating pair comes from a square root of R² at the mark.
    No fourth-power law, ordering, field, or complex label is assumed. -/
theorem hs_phase_forced (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a) :
    ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ =>
    zero t ((slide.along no t ft).mp ((zn t).mp zt)))
  have nz : ¬ Origin Q z := fun q => ne ((rot.1.origin fe).mp ((rot.1.origin zf).mp q))
  obtain ⟨U,V,g,ez'⟩ := (axes ez).resolve_left
    (fun oz => nz (fun t h => zero t ((oz t).mpr h)))
  have m := ir_pair rot.1 (rw_motion_reflect sym axes off g)
  have df : ir_push R U d f := ⟨e,z,ed,zf,ez'⟩
  have fd := (m.1.2.2 df f).mpr (rw_align (.inl rfl))
  have ea := (ir_aligned rot.1 fe da).mp fd
  have na : ¬ Origin Q a := fun q => ne ((rot.1.origin ed).mpr ((rot.1.origin da).mpr q))
  obtain ⟨H,G,i,p,ei,ia⟩ := (roots a ea).resolve_left na
  have h := rw_motion_reflect sym axes off p
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  exact ⟨H,G,i,j,p,ei,je,hs_root_separates sym rot fe zero slide oe axes off
    ek ke cover turn ed da m df h ei ia je⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i k m n p q s t u v x y z : X}
variable {A B H J N U V : X → X → Prop} {R : X → X → Prop}

/-- On the e line, the f tests are empty. This needs the perpendicular
    motion and the paired action, but no arithmetic or cyclic paths. -/
theorem hs_axis_quiet (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ex : Aligned Q e x) : sx_quiet Q f x := by
  rcases axes ex with ox|⟨H,J,p,ex'⟩
  · exact fun t _ h => zero t ((ox t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym axes off p) ex'
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))

/-- Derive the corresponding split on the other axis by transport. -/
theorem hs_axis_split (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (u : X) :
    (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u := by
  obtain ⟨b,bu⟩ := rot.1.right u
  rcases cover b with ⟨t,ft,bt⟩|eb
  · obtain ⟨v,tv,_,ev⟩ := rot.1.ray fe ft
    exact .inl ⟨v,ev,(rot.1.edge bu tv).mp bt⟩
  exact .inr (rr_quiet rot.1 fe bu (hs_axis_quiet sym rot fe zero axes off eb))

/-- Match the chosen axial contact to a preimage of the origin under
    the slide. Saturation ensures that the origin itself is fixed. -/
theorem hs_match_slide (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ A B, sc_pair Q A B ∧ A o o ∧ Chain A N k o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  obtain ⟨H,J,p,ek'⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have live : ¬ SameRow Q o n := by
    intro onrow
    have eo := pmx_row sym (pmx_of slide.toParallel) oe no onrow
    exact ne (fun t h => zero t ((eo t).mp h))
  obtain ⟨U,V,m,en'⟩ := (axes en).resolve_left live
  have ab := sc_join (rb_shift_back (rw_motion_reflect sym axes off p))
    (rw_motion_reflect sym axes off m)
  obtain ⟨A,pair,sat⟩ := ge_saturate ab
  obtain ⟨v,ov⟩ := ab.1.1 o
  have zv := (sc_origin ab ov).mp zero
  have vo : SameRow Q v o := fun t => ⟨fun q => (zv t q).elim,fun q => (zero t q).elim⟩
  exact ⟨A,_,pair,sat _ _ _ ov vo,n,sat _ _ _ ⟨e,ek',en'⟩ (fun _ => Iff.rfl),no⟩

/-- A slide need not itself be the old shift. Precompose it with the
    paired line motion matching the axial contact to the incoming row. -/
theorem hs_access_step (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (line : ∀ u, Aligned Q e u → sx_quiet Q f u)
    (cuts : ∀ u, (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  obtain ⟨A,B,p,oo,ko⟩ := hs_match_slide sym zero slide oe axes off cover ek ke
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have s := sx_graph sym zero ne
  have m := chain_parallel (parallel_under s.reverse (sc_link sym s p).parallel) slide.toParallel
  refine ⟨Chain A N,pmx_of m,⟨o,oo,oe⟩,?_⟩
  intro x u xu
  rcases cuts u with hit|quiet
  · exact .inl hit
  have uo : Same Q e u o := fun t et =>
    ⟨fun h => (quiet t et h).elim,fun h => (zero t h).elim⟩
  have xe := ((m.compare ne xu ko).mpr uo e (.inl rfl)).mpr ke
  refine .inr ⟨xe,?_⟩
  rcases cover u with ⟨t,ft,ut⟩|eu
  · obtain ⟨a,V,d,xa,ea⟩ := turn x xe
    exact .inr ⟨t,a,V,ft,ut,d,xa,ea⟩
  obtain ⟨y,xy,yu⟩ := xu
  have qu := line u eu
  have ey := (cover y).resolve_left (fun ⟨t,ft,yt⟩ => qu t ft ((slide.along yu t ft).mp yt))
  exact .inl ((p.1.2.2 xy e).mpr ey)

theorem hs_rebuild_step (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  exact hs_access_step sym zero slide oe axes off cover turn
    (fun _ => hs_axis_quiet sym rot fe zero axes off)
    (hs_axis_split sym rot fe zero axes off cover) ek ke

/-- The old shift and the entire path grid can be constructed together.
    This direction never uses a marked chart or a scalar theorem. -/
theorem hs_frame_restore (frame : hs_frame_input Q e o f R N) :
    ∃ M P, il_raw Q e o f M P := by
  obtain ⟨⟨sym,zero,level,rot,fe,slide,oe,cover,turn⟩,closed⟩ := frame
  have contact : ∃ k, Aligned Q e k ∧ Q k e := by
    rcases level with ee|⟨n,no,ne⟩
    · exact ⟨e,rw_align (.inl rfl),ee⟩
    exact ⟨n,(cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt)),ne⟩
  obtain ⟨k,ek,ke⟩ := contact
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z k (sym _ _ ke)
  have off := ge_off sym nf quiet
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have roots := (hs_closure_iff sym rot fe zero slide oe off ne).mp closed
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨M,m,me,step⟩ := hs_rebuild_step sym rot fe zero slide oe axes off cover turn ek ke
  have phase := hs_phase_forced sym rot fe zero slide oe axes off ek ke cover turn roots
  obtain ⟨P,grid⟩ := hs_pencil_grid sym rot fe zero slide oe off phase roots
  exact ⟨M,P,sym,m,me,quiet,nf,step,grid⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i n p q s t x z : X}
variable {H J N U V : X → X → Prop} {R : X → X → Prop}
open Concise.ContactInput (edgeReturn)

/-- The perpendicular symmetry may use a different representative of
    the transverse direction. Transfer the empty tests along its orbit. -/
theorem hs_frame_cover (w : rw_marked Q e o f M D P)
    (rot : hs_perp_motion Q R) (ge : R a e) (x : X) :
    (∃ t, Radial Q a t ∧ Q x t) ∨ Aligned Q e x := by
  have zero := ra_origin w
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ge).mp z)
  rcases rsl_test w na x with hit|quiet
  · exact .inl hit
  have fa := (rsl_reverse_line w a).mp (fun t et => hs_perp_line rot ge (rw_align et))
  obtain ⟨U,V,p,fa'⟩ := rsl_orbit w (rsl_nf w) na fa
  have ox : Same Q a o x := fun t at' =>
    ⟨fun q => (zero t q).elim,fun q => (quiet t at' q).elim⟩
  have s := rsl_read w.1 (rb_shift_back p) fa' ox
  exact .inr ((rs_line w zero x).mp (fun t ft xt => zero t ((s t ft).mpr xt)))

/-- Relative to any recovered chart the same incoming row represents
    the additive opposite, even if the proposed mark has the wrong size. -/
theorem hs_slide_opposite (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o) : IntrinsicSum Q e n b := by
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage w.1 rot fe zero slide oe no zf
  exact (ag_rows w am_refl zn am_refl).mp (an_swap w (hs_motion_twice w rot zf fe))

/-- The mark is admissible precisely when it contacts itself or a
    predecessor of the origin. Either test uses just the original Q. -/
theorem hs_slide_level (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    rw_at Q e ↔ Q e e ∨ ∃ n, N n o ∧ Q n e := by
  apply Iff.trans ((un_mark_norm w).trans (un_level w))
  constructor
  · rintro (ee|⟨x,ex,xe⟩)
    · exact .inl ee
    obtain ⟨n,no⟩ := slide.toParallel.onto o
    have xn := an_unique w ex (hs_slide_opposite w rot fe zero slide oe no)
    exact .inr ⟨n,no,(xn e).mp xe⟩
  rintro (ee|⟨n,no,ne⟩)
  · exact .inl ee
  exact .inr ⟨n,hs_slide_opposite w rot fe zero slide oe no,ne⟩

/-- Conversely, the marked development supplies all inputs on Q.
    Only this direction invokes the recovered perpendicular motion. -/
theorem hs_frame_supply (w : rw_marked Q e o f M D P) :
    ∃ a R N, hs_frame_input Q e o a R N := by
  have zero := ra_origin w
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨a,ae⟩ := rot.1.right e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ae).mp z)
  have same : Same Q a o e := by
    intro t at'
    exact ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 a e ae t (total_aligned_flip (rw_align at')) (w.1 _ _ h)).elim⟩
  obtain ⟨N,slide,oe⟩ := ra_slides w a na o e same
  have grid := w.2.2.2.2.2.2.2
  have level := (hs_slide_level w rot ae zero slide oe).mp ⟨o,f,M,D,P,w⟩
  refine ⟨a,R,N,⟨w.1,zero,level,rot,ae,slide,oe,hs_frame_cover w rot ae,
    fun x _ => rs_turns w zero x⟩,hs_roots_close w.1 ?_⟩
  intro x ex
  rcases grid.2 x ex with xo|⟨H,J,i,_,_,pair,ei,ix,_⟩
  · exact .inl (fun t h => zero t ((xo t).mp h))
  exact .inr ⟨H,J,i,am_exact w pair,ei,ix⟩

/-- Equivalence is on the same binary relation. It does not identify
    individual choices of witnesses in the two presentations. -/
theorem hs_frame_iff : edgeReturn Q ↔ ∃ e o f R N, hs_frame_input Q e o f R N := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    exact ⟨e,o,hs_frame_supply w⟩
  rintro ⟨e,o,f,R,N,frame⟩
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  exact ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩

/-- The test identifies exactly those marks supporting a returned pair.
    The auxiliary marking introduced through edgeReturn need not use e. -/
theorem hs_frame_support :
    (∃ o f R N, hs_frame_input Q e o f R N) ↔ ∃ K L, rax_solution Q e K L := by
  apply Iff.trans _ un_support
  constructor
  · rintro ⟨o,f,R,N,frame⟩
    have h := hs_frame_iff.mpr ⟨e,o,f,R,N,frame⟩
    obtain ⟨a,b,c,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
    exact (hs_slide_level w rot fe zero slide oe).mpr level
  rintro ⟨o,f,M,D,P,w⟩
  exact ⟨o,hs_frame_supply w⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
