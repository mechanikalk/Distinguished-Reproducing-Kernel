import InterLive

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

def dc_raw (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_grid Q e o P

def dc_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, dc_raw Q e o f M D P

/-- Criterion at the recovered unit. -/
def dc_closed (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

def dc_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_closed Q e o P

/-- A turn carrying f to the live reference guarantees that f is live.
    The earlier reflection and origin proofs apply verbatim. -/
theorem dc_live (w : dc_raw Q e o f M D P) : il_raw Q e o f M P := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  exact ⟨sym,m,oe,q,fun z => pmx_live sym step ((d.origin fe).mp z),s,g⟩

theorem dc_reflection (h : dc_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,D,P,w⟩ := h
  exact il_reflection (Q := Q) (e := e) ⟨o,f,M,P,dc_live w⟩

theorem dc_outside (w : dc_raw Q e o f M D P) : ¬ ∀ y, Aligned Q e y :=
  il_outside (dc_live w)

theorem dc_excluded (w : dc_raw Q e o f M D P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o :=
  il_excluded (dc_live w) p ea

theorem dc_step (w : dc_raw Q e o f M D P) : pmx_step Q e o M :=
  il_step (dc_live w)

theorem dc_raw_axis (w : dc_raw Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a :=
  il_raw_axis (dc_live w) ax

theorem dc_origin (w : dc_raw Q e o f M D P) : Origin Q o :=
  il_origin (dc_live w)

/-- Agreement at the mark forces agreement on every input row, and on
    every row read backwards through the respective partner. -/
theorem dc_faithful (w : dc_raw Q e o f M D P)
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
    have xt := rw_motion_fixed w.1 (dc_axes g) (dc_outside w) both ee
      (show Chain C (fun x y => H y x) x t from ⟨u,sat _ _ _ xu (fun _ => Iff.rfl),tu⟩)
    exact rw_pair_congr q tu yv (fun k => (xt k).symm.trans (xy k))
  intro x y z xz yz
  exact rw_motion_other w.1 (dc_axes g) (dc_outside w) both ee
    (show Chain B (fun x y => J y x) x y from ⟨z,xz,yz⟩)

/-- One chosen path at each destination forces the cyclic reading
    for every pair, even when distinct names give the same row. -/
theorem dc_cyclic (w : dc_raw Q e o f M D P) : phl_read Q e P := by
  intro A B p
  obtain ⟨a,ea⟩ := p.1.1 e
  have upgrade := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨⟨T,_,_,pt,_⟩,grid⟩ := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,m,ei,ia,b,c,d,z,be,bc,cz,da,dz⟩ :=
    (grid a (p.1.aligned ea)).resolve_left (dc_excluded w p ea)
  have fwd := upgrade _ _ pt
  have eq := dc_faithful w (upgrade _ _ (pmv_join m m)) p ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl)
  obtain ⟨b',be'⟩ := p.2.1.2.1 e
  obtain ⟨d',da'⟩ := p.2.1.2.1 a
  obtain ⟨c',bc'⟩ := fwd.1.1 b'
  obtain ⟨u,cu⟩ := p.1.1 c'
  obtain ⟨v,dv⟩ := fwd.1.1 d'
  have zu := eq.1 _ _ _ _ cz cu (rw_pair_congr fwd bc bc' (eq.2 _ _ _ be be'))
  have zv := rw_pair_congr fwd dz dv (eq.2 _ _ _ da da')
  exact ⟨u,v,⟨c',⟨b',be',bc'⟩,cu⟩,⟨a,ea,d',da',dv⟩,fun k => (zu k).symm.trans (zv k)⟩

theorem dc_raw_exact (w : dc_raw Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem dc_raw_phase (w : dc_raw Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,dc_raw_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem dc_cross (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := dc_cyclic w A B h
  exact (dc_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem dc_outer (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := dc_cross w h xy ty ti cx cd dz
  exact am_trans (dc_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem dc_middle (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := dc_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := dc_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem dc_square (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := dc_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (dc_outer w h yc dc dt xy xb bv)

/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem dc_raw_root (w : dc_raw Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (dc_excluded w h ea)
  have q := dc_raw_exact w p
  have r := dc_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem dc_central (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨A,B,q,r⟩ := dc_raw_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (dc_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem dc_normal (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := dc_cross w h xa ua ui bx bj jk
  have lk := dc_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))

/-- Incoming contact and its two-step motion, before choosing a unit. -/
theorem dc_incoming (w : dc_raw Q e o f M D P) :
    ∃ H J i k, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have zero := dc_origin w
  obtain ⟨ke,h⟩ := (w.2.2.2.2.2.2.1 k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  obtain ⟨H,J,i,p,ei,ik,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun r => zero e ((r e).mp ke))
  exact ⟨H,J,i,k,dc_raw_exact w p,ei,ik,ke⟩

theorem dc_other (w : dc_raw Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := dc_central w s ez zr ei ik
  have c := (dc_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)
/-- A single enlargement by equal output rows serves every cyclic
    path and every new mark on the same orbit. -/
theorem dc_paths (w : dc_raw Q e o f M D P) (p : sc_pair Q H J) (ei : H e i) :
    ∃ U, (∃ T a b, pmv_pair Q U T ∧ U i a ∧ T b i ∧ ¬ SameRow Q a b) ∧
      ∀ A B a, sc_pair Q A B → A i a → op_path U A B i a := by
  obtain ⟨T,x,y,m,ex,ye,ne⟩ := w.2.2.2.2.2.2.2.1
  have t := dc_raw_exact w m
  obtain ⟨U,q,inc⟩ := ge_saturate t
  obtain ⟨a,ia⟩ := t.1.1 i
  obtain ⟨b,bi⟩ := t.2.1.2.1 i
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,yd⟩ := p.1.1 y
  have ac := dc_central w p ei ia ex xc
  have bd := dc_other w t p ei bi ye yd
  refine ⟨U,⟨T,a,b,pmv_of q,inc _ _ _ ia am_refl,bi,fun row =>
    ne ((ge_rows p xc yd).mpr (am_trans (am_rev ac) (am_trans row bd)))⟩,?_⟩
  intro A B a s ia
  obtain ⟨l,li⟩ := s.2.1.2.1 i
  obtain ⟨r,lr⟩ := t.1.1 l
  obtain ⟨v,rv⟩ := s.1.1 r
  obtain ⟨k,ka⟩ := s.2.1.2.1 a
  obtain ⟨z,kz⟩ := t.1.1 k
  exact ⟨l,r,k,v,li,inc _ _ _ lr am_refl,rv,ka,inc _ _ _ kz (dc_cross w s ia ka kz li lr rv)⟩

/-- A two-step move from e to an axial contact determines its own
    intermediate mark. The companion moves the contact twice back
    to the original row. Commutation with the reversed companion
    then forces the period at the intermediate mark. -/
theorem dc_period (w : dc_raw Q e o f M D P)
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
  have az := dc_touch grid ((t.1.2.2 ia e).mp ri) rz ai zi
  have ue := dc_touch grid ru (rw_align (.inl rfl)) uk ek
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨r,rv⟩ := q.1.2.1 v
  obtain ⟨s,zs⟩ := p.1.1 z
  obtain ⟨l,sl⟩ := q.1.1 s
  have rs := dc_normal w p uv rv zu zs
  have vl := (ge_rows q rv sl).mp rs
  have vi := (ge_rows p uv ei).mp ue
  obtain ⟨x,xa⟩ := p.1.2.1 a
  obtain ⟨y,yz⟩ := p.1.2.1 z
  have same := (dc_faithful w (sc_join p t) (sc_join p (sc_join p q))
    ⟨i,ei,ia⟩ ⟨i,ei,k,ik,kz⟩ az).1
  have bl := same x y b l ⟨a,xa,ab⟩ ⟨z,yz,s,zs,sl⟩ ((ge_rows p xa yz).mpr az)
  exact fun d => (bl d).trans ((vl d).symm.trans (vi d))

#print axioms dc_raw
#print axioms dc_at
#print axioms dc_closed
#print axioms dc_marked
#print axioms dc_live
#print axioms dc_reflection
#print axioms dc_outside
#print axioms dc_excluded
#print axioms dc_step
#print axioms dc_raw_axis
#print axioms dc_origin
#print axioms dc_faithful
#print axioms dc_cyclic
#print axioms dc_raw_exact
#print axioms dc_raw_phase
#print axioms dc_cross
#print axioms dc_outer
#print axioms dc_middle
#print axioms dc_square
#print axioms dc_raw_root
#print axioms dc_central
#print axioms dc_normal
#print axioms dc_incoming
#print axioms dc_other
#print axioms dc_paths
#print axioms dc_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
