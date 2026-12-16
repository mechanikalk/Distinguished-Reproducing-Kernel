import ReturnArithmeticCentral

/-! Unit normalization from contacts. Read un_rows and un_iff at the end.
    This is a standalone module relative to the earlier Lean build.
    Do not import the other Unit modules into this file. -/

namespace Concise.ContactInput

def unscaled {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M D P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

#print axioms unscaled
end Concise.ContactInput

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

/- 1. Contact reflection, faithfulness and the cyclic paths -/

/-- Delete the period test. All subsequent arguments in this module
    use only this weaker hypothesis. These are the period-independent
    steps of the earlier row reflection and centrality arguments. -/
def un_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      op_path P (Chain H H) (Chain J J) e a

def un_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ un_grid Q e o D P

def un_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, un_marked Q e o f M D P

theorem un_axes (g : un_grid Q e o D P) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g.2 _ al with row|⟨H,J,i,_,_,pair,ei,ia,_⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr ⟨_,_,pmv_join pair pair,i,ei,ia⟩

theorem un_outside (w : un_marked Q e o f M D P) : ¬ ∀ y, Aligned Q e y := by
  obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  exact ge_off sym (fun z => pmx_live sym step ((d.origin fe).mp z)) q

/-- Exact contact preservation follows for every positive pair on
    the raw relation, including presentations with repeated rows. -/
theorem un_reflection (h : un_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,D,P,w⟩ := h
  exact fun _ _ p => rw_motion_reflect w.1 (un_axes w.2.2.2.2.2.2.2) (un_outside w) p

/-- A positive contact on the reference axis determines its row.
    The two possible exceptional representatives need not be equal. -/
theorem un_touch (g : un_grid Q e o D P) (ax : Aligned Q e x)
    (ay : Aligned Q e y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  rcases un_axes g ax with ox|⟨_,_,p,ex⟩
  · rcases un_axes g ay with oy|⟨_,_,p,ey⟩
    · exact fun k => (ox k).symm.trans (oy k)
    exact ge_touch ((p.1.2.2 ey x).mp (total_aligned_flip ax)) xt yt
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex y).mp (total_aligned_flip ay))) xt yt

theorem un_moving (w : un_marked Q e o f M D P) : ¬ rb_still Q e := by
  intro still
  have upgrade := un_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨T,i,j,p,ei,je,no⟩ := w.2.2.2.2.2.2.2.1
  have pair := upgrade _ _ p
  exact no fun k => (still _ _ pair i ei k).symm.trans
    (still _ _ (rb_shift_back (sc_swap w.1 pair)) j je k)

/-- An exceptional row cannot be the destination of any paired motion. -/
theorem un_excluded (w : un_marked Q e o f M D P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o := by
  intro ao
  have moving := un_moving w
  have upgrade := un_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨sym,m,oe,q,_,_,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have contact := (pmx_contact sym step q).2
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((s _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => (contact _ _ xu).mp xe t rt ut)).2
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
    exact ⟨a,V,v,xa,ra⟩
  have pin {x u} (xu : M x u) (eu : sx_quiet Q e u) (fu : sx_quiet Q f u) :=
    (part xu ((contact _ _ xu).mpr eu)).resolve_right
      (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jy⟩ := m.2.1 y
    exact pmx_row sym m ix jy (un_touch g (pin ix ex fx) (pin jy ey fy)
      ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))
  apply pmx_fixed sym step loc q joint _ moving
  intro x rx
  rcases un_axes g (rw_align rx) with ox|⟨_,_,h,ex⟩
  · obtain ⟨H,w,hit⟩ := ge_saturate p
    exact ⟨_,_,w,hit _ _ _ ea (fun k => (ao k).trans (ox k))⟩
  exact ⟨_,_,upgrade _ _ h,ex⟩

/-- Agreement at the mark forces agreement on every input row, and on
    every row read backwards through the respective partner. -/
theorem un_faithful (w : un_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (eb : H e b) (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → SameRow Q x y → SameRow Q u v) ∧
    (∀ x y z, B x z → J y z → SameRow Q x y) := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨C,m,sat⟩ := ge_saturate p
  have both := pmv_of (sc_join m (rb_shift_back q))
  have ee : Chain C (fun x y => H y x) e e := ⟨b,sat _ _ _ ea ab,eb⟩
  constructor
  · intro x y u v xu yv xy
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed w.1 (un_axes g) (un_outside w) both ee
      (show Chain C (fun x y => H y x) x t from ⟨u,sat _ _ _ xu (fun _ => Iff.rfl),tu⟩)
    exact rw_pair_congr q tu yv (fun k => (xt k).symm.trans (xy k))
  intro x y z xz yz
  exact rw_motion_other w.1 (un_axes g) (un_outside w) both ee
    (show Chain B (fun x y => J y x) x y from ⟨z,xz,yz⟩)

/-- One chosen path at each destination forces the cyclic reading
    for every pair, even when distinct names give the same row. -/
theorem un_cyclic (w : un_marked Q e o f M D P) : phl_read Q e P := by
  intro A B p
  obtain ⟨a,ea⟩ := p.1.1 e
  have upgrade := un_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨⟨T,_,_,pt,_⟩,grid⟩ := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,_,_,m,ei,ia,_,_,_,b,c,d,z,be,bc,cz,da,dz⟩ :=
    (grid a (p.1.aligned ea)).resolve_left (un_excluded w p ea)
  have fwd := upgrade _ _ pt
  have eq := un_faithful w (upgrade _ _ (pmv_join m m)) p ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl)
  obtain ⟨b',be'⟩ := p.2.1.2.1 e
  obtain ⟨d',da'⟩ := p.2.1.2.1 a
  obtain ⟨c',bc'⟩ := fwd.1.1 b'
  obtain ⟨u,cu⟩ := p.1.1 c'
  obtain ⟨v,dv⟩ := fwd.1.1 d'
  have zu := eq.1 _ _ _ _ cz cu (rw_pair_congr fwd bc bc' (eq.2 _ _ _ be be'))
  have zv := rw_pair_congr fwd dz dv (eq.2 _ _ _ da da')
  exact ⟨u,v,⟨c',⟨b',be',bc'⟩,cu⟩,⟨a,ea,d',da',dv⟩,fun k => (zu k).symm.trans (zv k)⟩

theorem un_exact (w : un_marked Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  un_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem un_phase (w : un_marked Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,un_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem un_cross (w : un_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := un_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := un_cyclic w A B h
  exact (un_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem un_outer (w : un_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := un_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := un_cross w h xy ty ti cx cd dz
  exact am_trans (un_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem un_middle (w : un_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := un_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := un_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := un_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem un_square (w : un_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := un_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := un_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (un_outer w h yc dc dt xy xb bv)


/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem un_root (w : un_marked Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,_,_,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (un_excluded w h ea)
  have q := un_exact w p
  have r := un_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem un_central (w : un_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := un_phase w
  obtain ⟨A,B,q,r⟩ := un_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (un_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem un_normal (w : un_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := un_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := un_cross w h xa ua ui bx bj jk
  have lk := un_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))

/- 2. The starting sentence and the forgetful implication -/

theorem un_literal : Concise.ContactInput.unscaled Q ↔ ∃ e, un_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,⟨dl,dr,turn⟩,fe,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      ⟨dl,dr,turn⟩,fe,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,d,fe,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,?_,⟨d.left,d.right,fun a b => d.edge a b⟩,
    fe,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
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
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩

theorem un_forget (w : rw_marked Q e o f M D P) : un_marked Q e o f M D P := by
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,d,fe,split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,path⟩

theorem un_weaken (h : Concise.ContactInput.rows Q) : Concise.ContactInput.unscaled Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  exact un_literal.mpr ⟨_,_,_,_,_,_,un_forget w⟩

/- 3. The blank row and incoming contact -/

/-- The origin argument is valid before the period test. -/
theorem un_step (w : un_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem un_axis (w : un_marked Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases un_axes w.2.2.2.2.2.2.2 ax with ox|⟨H,J,p,ea⟩
  · exact .inl (fun t => (ox t).symm)
  exact .inr ⟨H,J,un_reflection ⟨o,f,M,D,P,w⟩ _ _ p,ea⟩

theorem un_part (w : un_marked Q e o f M D P) (xu : M x u) (xe : Q x e) :
    Aligned Q e x ∨ ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have off := ((pmx_contact w.1 (un_step w) w.2.2.2.1).2 _ _ xu).mp xe
  exact ((w.2.2.2.2.2.2.1 _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => off t rt ut)).2

theorem un_local (w : un_marked Q e o f M D P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨u,xu⟩ := w.2.1.1 x
  rcases un_part w xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
  · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
  exact ⟨a,V,v,xa,ra⟩

theorem un_pin (w : un_marked Q e o f M D P) (xu : M x u) (eu : sx_quiet Q e u)
    (fu : sx_quiet Q f u) : Aligned Q e x :=
  (un_part w xu (((pmx_contact w.1 (un_step w) w.2.2.2.1).2 _ _ xu).mpr eu)).resolve_right
    (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)

theorem un_joint (w : un_marked Q e o f M D P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  intro x y ex fx ey fy
  obtain ⟨i,ix⟩ := w.2.1.2.1 x
  obtain ⟨j,jy⟩ := w.2.1.2.1 y
  have contact := (pmx_contact w.1 (un_step w) w.2.2.2.1).2
  exact pmx_row w.1 w.2.1 ix jy (un_touch w.2.2.2.2.2.2.2
    (un_pin w ix ex fx) (un_pin w jy ey fy)
    ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))

theorem un_miss (w : un_marked Q e o f M D P) : ¬ ∃ k, Q e k ∧ Q o k := by
  rintro ⟨k,ek,ok⟩
  apply pmx_fixed w.1 (un_step w) (un_local w) w.2.2.2.1 (un_joint w) _ (un_moving w)
  intro a ra
  apply (un_axis w (rw_align ra)).resolve_left
  intro ao
  obtain rfl := ra.resolve_right fun h => h ⟨k,ek,(ao k).mpr ok⟩
  exact un_excluded w (sc_refl Q) rfl ao

theorem un_fixed (w : un_marked Q e o f M D P) : rb_still Q o := by
  intro A B p z oz
  have al := (p.1.2.2 oz e).mp (rw_align (.inr (un_miss w)))
  rcases un_axis w al with zo|⟨_,_,h,ez⟩
  · exact fun k => (zo k).symm
  exact (un_excluded w (sc_join h (rb_shift_back p)) ⟨z,ez,oz⟩ (fun _ => Iff.rfl)).elim

theorem un_alone (w : un_marked Q e o f M D P) (ox : Q o x) : SameRow Q x o := by
  have stop := rb_still_next w.1 (un_fixed w) ox
  have rx : Radial Q e x := by
    right
    rintro ⟨k,ek,xk⟩
    exact un_moving w (rb_still_next w.1 (rb_still_next w.1 stop xk) (w.1 _ _ ek))
  rcases un_axis w (rw_align rx) with row|⟨_,_,p,ex⟩
  · exact row
  have row := stop _ _ (rb_shift_back p) e ex
  obtain ⟨b,be⟩ := (pmx_contact w.1 (un_step w) w.2.2.2.1).1
  obtain rfl := rx.resolve_right fun h => h ⟨b,w.1 _ _ be,(row b).mpr (w.1 _ _ be)⟩
  exact (un_moving w stop).elim

/-- A loop at the exception would force the forward shift to send
    neighbors of one contact into its row. This forces the transverse
    mark onto the reference axis, contradicting its quiet readings. -/
theorem un_origin (w : un_marked Q e o f M D P) : Origin Q o := by
  have step := un_step w
  have q := w.2.2.2.1
  have sym := w.1
  intro r h
  have oo : Q o o := (un_alone w h o).mp (sym _ _ h)
  have fo : ¬ SameRow Q f o := fun row => q o (.inr (un_miss w)) ((row o).mpr oo)
  have oe : ¬ Q o e := fun hit => un_excluded w (sc_refl Q) rfl (un_alone w hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (un_axis w (rw_align rt)).resolve_left
    (fun row => oe ((row e).mp (sym _ _ et)))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (un_axis w ef).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : ¬ SameRow Q v o := fun row => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr (un_miss w)) ((row o).mpr oo)
  have live {i u} (iu : M i u) (uo : SameRow Q u o) (io : SameRow Q i o) : False :=
    oe (sym _ _ ((pmx_row sym step.1 iu step.2.1 io o).mp ((uo o).mpr oo)))
  have spread {i j u v k} (iv : M i v) (vo : SameRow Q v o)
      (ju : M j u) (ik : Q i k) (jk : Q j k) : SameRow Q u o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := un_alone w ((un_alone w os k).mp (sym _ _ ks))
      exact live iv vo (un_alone w ((kEq i).mp (sym _ _ ik)))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) iv ju (rb_shift_meet sym ik jk)
    exact un_alone w (sym _ _ ((same _ ko).mp ((vo o).mpr oo)))
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have idO : SameRow Q o o := fun _ => Iff.rfl
  have tx : Aligned Q t x :=
    rw_align (.inr fun ⟨k,tk,xk⟩ => vo (spread xo idO tv xk tk))
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (un_axis w ex).resolve_left (live xo idO)
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : ¬ SameRow Q u o := fun row => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    (rw_align (.inr fun ⟨k,fk,tk⟩ => vo (spread fu row tv fk tk)))))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    (rw_align (.inr fun ⟨k,fk,xk⟩ => uo (spread xo idO fu xk fk)))))

/-- Incoming contact and its two-step motion, before choosing a unit. -/
theorem un_incoming (w : un_marked Q e o f M D P) :
    ∃ H J i k u v, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e ∧ D e u ∧ D i v ∧ H u v := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have zero := un_origin w
  obtain ⟨ke,h⟩ := (w.2.2.2.2.2.2.1 k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  obtain ⟨H,J,i,u,v,p,ei,ik,eu,iv,uv,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun r => zero e ((r e).mp ke))
  exact ⟨H,J,i,k,u,v,un_exact w p,ei,ik,ke,eu,iv,uv⟩

/- 4. Period at the intermediate mark -/

/-- A two-step move from e to an axial contact determines its own
    intermediate mark. The companion moves the contact twice back
    to the original row. Commutation with the reversed companion
    then forces the period at the intermediate mark. -/
theorem un_period (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (t : sc_pair Q A B) (ia : A i a) (ai : Q a i) (ab : A a b) :
    SameRow Q b i := by
  have grid := w.2.2.2.2.2.2.2
  have q := sc_swap w.1 p
  obtain ⟨z,kz⟩ := q.1.1 k
  obtain ⟨u,zu⟩ := q.1.1 z
  have zi := (q.2.2 kz ei).mp ke
  have uk := (q.2.2 zu ik).mp zi
  have ek := w.1 _ _ ke
  have ri := p.1.aligned ei
  have rk := (p.1.2.2 ik e).mp ri
  have rz := (q.1.2.2 kz e).mp rk
  have ru := (q.1.2.2 zu e).mp rz
  have az := un_touch grid ((t.1.2.2 ia e).mp ri) rz ai zi
  have ue := un_touch grid ru (rw_align (.inl rfl)) uk ek
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨r,rv⟩ := q.1.2.1 v
  obtain ⟨s,zs⟩ := p.1.1 z
  obtain ⟨l,sl⟩ := q.1.1 s
  have rs := un_normal w p uv rv zu zs
  have vl := (ge_rows q rv sl).mp rs
  have vi := (ge_rows p uv ei).mp ue
  obtain ⟨x,xa⟩ := p.1.2.1 a
  obtain ⟨y,yz⟩ := p.1.2.1 z
  have same := (un_faithful w (sc_join p t) (sc_join p (sc_join p q))
    ⟨i,ei,ia⟩ ⟨i,ei,k,ik,kz⟩ az).1
  have bl := same x y b l ⟨a,xa,ab⟩ ⟨z,yz,s,zs,sl⟩ ((ge_rows p xa yz).mpr az)
  exact fun d => (bl d).trans ((vl d).symm.trans (vi d))

/- 5. Transport of the distinguishing motion -/

theorem un_other (w : un_marked Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := un_central w s ez zr ei ik
  have c := (un_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)
/-- A single enlargement by equal output rows serves every cyclic
    path and every new mark on the same orbit. -/
theorem un_paths (w : un_marked Q e o f M D P) (p : sc_pair Q H J) (ei : H e i) :
    ∃ U, (∃ T a b, pmv_pair Q U T ∧ U i a ∧ T b i ∧ ¬ SameRow Q a b) ∧
      ∀ A B a, sc_pair Q A B → A i a → op_path U A B i a := by
  obtain ⟨T,x,y,m,ex,ye,ne⟩ := w.2.2.2.2.2.2.2.1
  have t := un_exact w m
  obtain ⟨U,q,inc⟩ := ge_saturate t
  obtain ⟨a,ia⟩ := t.1.1 i
  obtain ⟨b,bi⟩ := t.2.1.2.1 i
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,yd⟩ := p.1.1 y
  have ac := un_central w p ei ia ex xc
  have bd := un_other w t p ei bi ye yd
  refine ⟨U,⟨T,a,b,pmv_of q,inc _ _ _ ia am_refl,bi,fun row =>
    ne ((ge_rows p xc yd).mpr (am_trans (am_rev ac) (am_trans row bd)))⟩,?_⟩
  intro A B a s ia
  obtain ⟨l,li⟩ := s.2.1.2.1 i
  obtain ⟨r,lr⟩ := t.1.1 l
  obtain ⟨v,rv⟩ := s.1.1 r
  obtain ⟨k,ka⟩ := s.2.1.2.1 a
  obtain ⟨z,kz⟩ := t.1.1 k
  exact ⟨l,r,k,v,li,inc _ _ _ lr am_refl,rv,ka,inc _ _ _ kz (un_cross w s ia ka kz li lr rv)⟩

/- 6. Transport of the shift -/

/-- Displace at the new mark by entering through the inverse partner
    and leaving through the forward motion. -/
def un_shift (H J M : X → X → Prop) (x y : X) :=
  ∃ a b, J a x ∧ M a b ∧ H b y

theorem un_parallel (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J) :
    pmx_map Q H := by
  refine ⟨p.1.1,p.1.2.1,?_⟩
  intro k x y u v _ xu yv s t rt
  obtain ⟨a,ta⟩ := p.2.1.2.1 t
  have ra := (p.2.1.2.2 ta k).mpr (rw_align rt)
  exact (p.2.2 xu ta).symm.trans
    (((rw_same sym).mpr s a (rw_line.mpr ra)).trans (p.2.2 yv ta))

theorem un_shift_map (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (m : pmx_map Q M) : pmx_map Q (un_shift H J M) := by
  have enter := un_parallel sym (rb_shift_back (sc_swap sym p))
  have leave := un_parallel sym p
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.2.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := p.1.2.1 y
    obtain ⟨a,ab⟩ := m.2.1 b
    obtain ⟨x,ax⟩ := p.2.1.1 a
    exact ⟨x,a,b,ax,ab,by'⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ s
  exact leave.2.2 nk bu dv (m.2.2 nk ab cd (enter.2.2 nk ax cy s))

theorem un_along (m : LineMotion Q H) (ei : H e i) (r : Aligned Q e a) :
    Aligned Q i a :=
  total_aligned_flip ((m.2.2 ei a).mp (total_aligned_flip r))

theorem un_hit (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (bu : H b u) (r : Radial Q e t) (bt : Q b t) :
    ∃ v, Radial Q i v ∧ Q u v := by
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have ev := (p.2.1.2.2 tv e).mp (rw_align r)
  exact rw_hit sym (rw_line.mpr (un_along p.1 ei ev)) ((p.2.2 bu tv).mp bt)

theorem un_shift_step (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (fj : H f j) (s : rw_step Q e f M) : rw_step Q i j (un_shift H J M) := by
  rintro x u ⟨a,b,ax,ab,bu⟩
  rcases s _ _ ab with ⟨t,r,bt⟩|⟨ae,w⟩
  · exact .inl (un_hit sym p ei bu r bt)
  refine .inr ⟨(sc_swap sym p).2.2 ax ei |>.mp ae,?_⟩
  rcases w with ea|⟨t,d,V,r,bt,g,ad,ed⟩
  · exact .inl (un_along p.1 ei ((p.2.1.2.2 ax e).mp ea))
  obtain ⟨v,rv,uv⟩ := un_hit sym p fj bu r bt
  obtain ⟨c,xc⟩ := g.left x
  have dc : ir_push V J d c := ⟨a,x,ad,xc,ax⟩
  have ec := ((ir_pair g (sc_swap sym p)).1.2.2 dc e).mp ed
  exact .inr ⟨v,c,V,rv,uv,g,xc,un_along p.1 ei ec⟩

/- 7. Transport of the transverse turn -/

/-- Comparing a motion and its conjugate at the initial mark
    suffices for the square to commute on every row. -/
theorem un_turn (w : un_marked Q e o f M D P) (p : sc_pair Q A B)
    (et : A e t) (eu : D e u) (tv : D t v) (uv : A u v)
    (xy : A x y) (xa : D x a) (yb : D y b) (ac : A a c) : SameRow Q b c := by
  have d := w.2.2.2.2.1
  obtain ⟨s,sc⟩ := d.right c
  have q := ir_pair d.flip p
  have first : ir_push (fun a b => D b a) A e t := ⟨u,v,eu,tv,uv⟩
  have second : ir_push (fun a b => D b a) A x s := ⟨a,c,xa,sc,ac⟩
  exact (ir_push_row d yb sc).mp ((un_faithful w p q et first am_refl).1
    x x y s xy second am_refl)

/-- The same turn, with every name of each image row admitted. -/
def un_turn_sat (Q D : X → X → Prop) (x y : X) :=
  ∃ z, D x z ∧ SameRow Q z y

/-- Symmetry makes equality of contact rows also equality of columns. -/
theorem un_turn_bridge (d : Bridge Q Q D) (sym : ∀ x y, Q x y → Q y x) :
    Bridge Q Q (un_turn_sat Q D) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := d.left x
    exact ⟨y,y,xy,am_refl⟩
  · intro y
    obtain ⟨x,xy⟩ := d.right y
    exact ⟨x,y,xy,am_refl⟩
  rintro x y a b ⟨u,xu,ua⟩ ⟨v,yv,vb⟩
  exact (d.edge xu yv).trans ((ua v).trans (rw_column sym vb))

theorem un_turn_points (w : un_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (eu : D e u) (iv : D i v) (uv : H u v) (fj : H f j) :
    un_turn_sat Q D j i ∧ sx_quiet Q i j := by
  obtain ⟨b,jb⟩ := w.2.2.2.2.1.left j
  refine ⟨⟨b,jb,un_turn w p ei eu iv uv fj w.2.2.2.2.2.1 jb ei⟩,?_⟩
  have quiet := oc_quiet w.1 p fj w.2.2.2.1
  intro t rt jt
  have te := (p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt))
  obtain ⟨a,ra,row⟩ := total_aligned_flip te
  exact quiet a ra ((rw_column w.1 row).mpr jt)

/- 8. Recovering the period at all required destinations -/

/-- Use the old two-step test on the composite that first undoes H.
    A single test at e controls the value at i and the transverse square. -/
theorem un_move_root (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (q : sc_pair Q A B) (ea : A e a) :
    ∃ G T t u v b, sc_pair Q G T ∧ G i t ∧ G t b ∧ SameRow Q b a ∧
      D i u ∧ D t v ∧ ∃ c, G u c ∧ SameRow Q v c := by
  have m := sc_join (rb_shift_back p) q
  obtain ⟨y,ey⟩ := m.1.1 e
  obtain ⟨G,T,x,r,s,h,ex,xy,er,xs,rs,_⟩ :=
    (w.2.2.2.2.2.2.2.2 y (m.1.aligned ey)).resolve_left (un_excluded w m ey)
  have g := un_exact w h
  obtain ⟨t,it⟩ := g.1.1 i
  obtain ⟨b,tb⟩ := g.1.1 t
  have ba := (un_faithful w (sc_join g g) m ⟨x,ex,xy⟩ ey am_refl).1 i i b a
    ⟨t,it,tb⟩ ⟨e,ei,ea⟩ am_refl
  obtain ⟨u,iu⟩ := w.2.2.2.2.1.left i
  obtain ⟨v,tv⟩ := w.2.2.2.2.1.left t
  obtain ⟨c,uc⟩ := g.1.1 u
  exact ⟨G,T,t,u,v,b,g,it,tb,ba,iu,tv,c,uc,un_turn w g ex er xs rs it iu tv uc⟩

/-- The unscaled grid supplies the complete grid at the intermediate
    mark. All closing paths have literal endpoints, even with aliases. -/
theorem un_grid_at (w : un_marked Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) :
    ∃ U, rw_grid Q i o (un_turn_sat Q D) U := by
  obtain ⟨U,phase,path⟩ := un_paths w p ei
  refine ⟨U,phase,?_⟩
  intro a ai
  have ae := total_aligned_flip ((p.1.2.2 ei a).mpr (total_aligned_flip ai))
  rcases un_axes w.2.2.2.2.2.2.2 ae with oa|⟨A,B,m,ea⟩
  · exact .inl (am_rev oa)
  obtain ⟨G,T,t,u,v,b,g,it,tb,ba,iu,tv,c,uc,vc⟩ := un_move_root w p ei (un_exact w m) ea
  obtain ⟨R,r,inc⟩ := am_full g
  have hit : Chain R R i a := ⟨t,inc _ _ _ _ it am_refl am_refl,inc _ _ _ _ tb am_refl ba⟩
  refine .inr ⟨R,T,t,u,v,pmv_of r,inc _ _ _ _ it am_refl am_refl,
    inc _ _ _ _ tb am_refl ba,⟨u,iu,am_refl⟩,⟨v,tv,am_refl⟩,inc _ _ _ _ uc am_refl (am_rev vc),
    ?_,path _ _ _ (sc_join r r) hit⟩
  intro contact
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,yz⟩ := g.1.1 y
  have zi := un_period w p ei ik ke (sc_join g g) ⟨t,it,tb⟩ ((ba i).mpr contact) ⟨y,by',yz⟩
  exact ⟨y,inc _ _ _ _ by' ba am_refl,inc _ _ _ _ yz am_refl zi⟩

/- 9. Normalization and equivalence on the same relation -/

open Concise.ContactInput

/-- Repeated names of the blank row may differ. Enlarge the partner
    within equal rows so that the shift has the specified literal endpoint. -/
theorem un_move_shift (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (fj : H f j) :
    ∃ N, pmx_map Q N ∧ N o i ∧ rw_step Q i j N := by
  have q := sc_swap w.1 p
  obtain ⟨T,r,s⟩ := ge_saturate q
  obtain ⟨a,oa⟩ := q.1.1 o
  have z := un_origin w
  have za := (sc_origin q oa).mp z
  have ao : SameRow Q a o :=
    fun t => ⟨fun h => (za t h).elim,fun h => (z t h).elim⟩
  have m := sc_swap w.1 r
  exact ⟨un_shift H T M,un_shift_map w.1 m w.2.1,
    ⟨o,e,s _ _ _ oa ao,w.2.2.1,ei⟩,un_shift_step w.1 m ei fj w.2.2.2.2.2.2.1⟩

/-- The intermediate point of any supplied commuting half-step to the
    incoming contact can serve as the normalized mark. Q and o stay fixed. -/
theorem un_normalize (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (eu : D e u) (iv : D i v) (uv : H u v) :
    ∃ j N U, H f j ∧ rw_marked Q i o j N (un_turn_sat Q D) U := by
  obtain ⟨j,fj⟩ := p.1.1 f
  obtain ⟨ji,quiet⟩ := un_turn_points w p ei eu iv uv fj
  obtain ⟨N,m,oi,step⟩ := un_move_shift w p ei fj
  obtain ⟨U,g⟩ := un_grid_at w p ei ik ke
  exact ⟨j,N,U,fj,w.1,m,oi,quiet,un_turn_bridge w.2.2.2.2.1 w.1,ji,step,g⟩

theorem un_select (w : un_marked Q e o f M D P) :
    ∃ i k H J, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e ∧
      ∃ j N U, H f j ∧ rw_marked Q i o j N (un_turn_sat Q D) U := by
  obtain ⟨H,J,i,k,_,_,p,ei,ik,ke,eu,iv,uv⟩ := un_incoming w
  exact ⟨i,k,H,J,p,ei,ik,ke,un_normalize w p ei ik ke eu iv uv⟩

/-- Whole-relation equivalence. The two existential marks may differ. -/
theorem un_rows (h : unscaled Q) : rows Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := un_literal.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := un_select w
  exact rw_literal.mpr ⟨_,_,_,_,_,_,r⟩

theorem un_iff : unscaled Q ↔ rows Q := ⟨un_rows,un_weaken⟩

#print axioms un_grid
#print axioms un_marked
#print axioms un_at
#print axioms un_axes
#print axioms un_outside
#print axioms un_reflection
#print axioms un_touch
#print axioms un_moving
#print axioms un_excluded
#print axioms un_faithful
#print axioms un_cyclic
#print axioms un_exact
#print axioms un_phase
#print axioms un_cross
#print axioms un_outer
#print axioms un_middle
#print axioms un_square
#print axioms un_root
#print axioms un_central
#print axioms un_normal
#print axioms un_move_root
#print axioms un_grid_at
#print axioms un_literal
#print axioms un_forget
#print axioms un_weaken
#print axioms un_step
#print axioms un_axis
#print axioms un_part
#print axioms un_local
#print axioms un_pin
#print axioms un_joint
#print axioms un_miss
#print axioms un_fixed
#print axioms un_alone
#print axioms un_origin
#print axioms un_incoming
#print axioms un_period
#print axioms un_other
#print axioms un_paths
#print axioms un_move_shift
#print axioms un_normalize
#print axioms un_select
#print axioms un_rows
#print axioms un_iff
#print axioms un_shift
#print axioms un_parallel
#print axioms un_shift_map
#print axioms un_along
#print axioms un_hit
#print axioms un_shift_step
#print axioms un_turn
#print axioms un_turn_sat
#print axioms un_turn_bridge
#print axioms un_turn_points

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
