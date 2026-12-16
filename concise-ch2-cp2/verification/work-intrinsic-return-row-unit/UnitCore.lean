import ReturnArithmeticCentral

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
