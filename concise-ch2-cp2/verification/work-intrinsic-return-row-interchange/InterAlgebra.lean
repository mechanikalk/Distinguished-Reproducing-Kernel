import InterCore

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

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

/- Scalar action on the reference line -/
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

/- Adjoints of scalar motions -/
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

/- Parallel transport and the two axes -/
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

/- Orbits and separation -/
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

/- Addition from compatible shifts -/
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

/- Distributivity -/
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

/- The contact at the normalized mark -/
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

/- Additive inverses and the two possible signs -/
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

/- Rotation of a scalar comparison -/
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

#print axioms dc_erase
#print axioms dc_forget
#print axioms dc_ra_step
#print axioms dc_ra_axis
#print axioms dc_ra_origin
#print axioms dc_ra_joint
#print axioms dc_am_exact
#print axioms dc_am_one_live
#print axioms dc_am_both
#print axioms dc_am_congr
#print axioms dc_am_move
#print axioms dc_am_one_right
#print axioms dc_am_total
#print axioms dc_am_null
#print axioms dc_am_is_zero
#print axioms dc_am_fixed_zero
#print axioms dc_am_closed
#print axioms dc_am_zero
#print axioms dc_am_zero_right
#print axioms dc_am_compose
#print axioms dc_am_cancel
#print axioms dc_am_reverse
#print axioms dc_am_inverse_iff
#print axioms dc_am_inverse
#print axioms dc_am_star_rev
#print axioms dc_am_star_axis
#print axioms dc_am_star_congr
#print axioms dc_am_star_total
#print axioms dc_am_star_move
#print axioms dc_am_adjoint
#print axioms dc_am_character
#print axioms dc_am_anti
#print axioms dc_rs_step
#print axioms dc_rs_active
#print axioms dc_rs_back
#print axioms dc_rs_line
#print axioms dc_rs_turns
#print axioms dc_rs_pair
#print axioms dc_rs_move
#print axioms dc_rs_aligned
#print axioms dc_rs_spread
#print axioms dc_rs_rigid
#print axioms dc_rs_normal
#print axioms dc_rs_reflect
#print axioms dc_rsl_nf
#print axioms dc_rsl_orbit
#print axioms dc_rsl_reverse
#print axioms dc_rsl_perp
#print axioms dc_rsl_test
#print axioms dc_rsl_move
#print axioms dc_rsl_join
#print axioms dc_rsl_reverse_line
#print axioms dc_rsl_detect
#print axioms dc_rsl_meet
#print axioms dc_rsl_fixed
#print axioms dc_rsl_slide
#print axioms dc_rsl_unit
#print axioms dc_rsl_axis
#print axioms dc_rsl_begin
#print axioms dc_ra_slides
#print axioms dc_af_orbit
#print axioms dc_af_change
#print axioms dc_af_back
#print axioms dc_af_shorten
#print axioms dc_af_separate
#print axioms dc_af_foot
#print axioms dc_af_live
#print axioms dc_af_cross
#print axioms dc_af_partner
#print axioms dc_ra_four
#print axioms dc_ag_rows
#print axioms dc_ag_group
#print axioms dc_ag_classify
#print axioms dc_ag_linear
#print axioms dc_ag_distrib
#print axioms dc_ad_aligned
#print axioms dc_ad_spread
#print axioms dc_ad_rigid
#print axioms dc_ad_agree
#print axioms dc_ad_axis
#print axioms dc_ad_compare
#print axioms dc_ad_right
#print axioms dc_rt_incoming
#print axioms dc_rt_contact
#print axioms dc_rt_return
#print axioms dc_rt_free
#print axioms dc_rt_loop
#print axioms dc_rt_cycle
#print axioms dc_an_group
#print axioms dc_an_swap
#print axioms dc_an_unique
#print axioms dc_an_axis
#print axioms dc_an_left
#print axioms dc_an_right
#print axioms dc_an_order_two
#print axioms dc_an_contact
#print axioms dc_an_bridge
#print axioms dc_an_sum_axis
#print axioms dc_ar_sym
#print axioms dc_ar_roll
#print axioms dc_ar_rotate
#print axioms dc_ar_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
