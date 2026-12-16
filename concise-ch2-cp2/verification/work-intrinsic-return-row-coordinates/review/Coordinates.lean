import InterReturn
import InterModels
import PolarComparison
import PolarScaling
import ReturnOrderField

/-! Complex scalars, return and completeness. Start with cq_return and cq_gap.
    This is a standalone module relative to the earlier Lean build.
    Do not import the other Coord modules into this file. -/

namespace Concise.ContactInput

def edgeReturn {X : Type} (Q : X → X → Prop) : Prop :=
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
  ∃ e o f M p, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ (¬ ∀ t, ¬ Q f t) ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i, pair H J ∧ H e i ∧ H i a ∧
        ∃ b c d j V W, pair V W ∧ twice J e b ∧ twice H b c ∧
          twice H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬ row j e

#print axioms edgeReturn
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

/- 1. Recovering one common motion from the forward edge test -/

/-- Write A = H² and B = J². A local paired motion carries the edge
    b → A b to p → A p, where b = B e. Its partner takes A p off
    the reference row. Only the label p is shared across destinations. -/
def ce_grid (Q : X → X → Prop) (e o p : X) :=
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      ∃ b c d j V W, pmv_pair Q V W ∧ Chain J J e b ∧ Chain H H b c ∧
        Chain H H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬ SameRow Q j e

def ce_raw (Q : X → X → Prop) (e o f : X) (M : X → X → Prop) (p : X) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sx_quiet Q e f ∧
    (¬ Origin Q f) ∧ rw_step Q e f M ∧ ce_grid Q e o p

theorem ce_axes (g : ce_grid Q e o p) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g a al with row|⟨H,J,i,h,ei,ia,_⟩
  · exact .inl (am_rev row)
  exact .inr ⟨_,_,pmv_join h h,i,ei,ia⟩

theorem ce_exact (w : ce_raw Q e o f M p) (m : pmv_pair Q H J) : sc_pair Q H J :=
  rw_motion_reflect w.1 (ce_axes w.2.2.2.2.2.2)
    (ge_off w.1 w.2.2.2.2.1 w.2.2.2.1) m

/-- This version of faithfulness only compares paired motions with
    the same literal value at the reference. -/
theorem ce_agree (w : ce_raw Q e o f M p) (h : sc_pair Q H J) (r : sc_pair Q A B)
    (ha : H e a) (ea : A e a) : ∀ x y z, H x y → A x z → SameRow Q y z := by
  intro x y z hx ax
  obtain ⟨t,ty⟩ := r.1.2.1 y
  have xt := rw_motion_fixed w.1 (ce_axes w.2.2.2.2.2.2)
    (ge_off w.1 w.2.2.2.2.1 w.2.2.2.1)
    (pmv_of (sc_join h (rb_shift_back r))) ⟨a,ha,ea⟩
    (show Chain H (fun s u => A u s) x t from ⟨y,hx,ty⟩)
  exact rw_pair_congr r ty ax (am_rev xt)

/-- The split at the shift edge from o to e forces at least one
    nonexceptional destination, so the local tests cannot be vacuous. -/
theorem ce_active (w : ce_raw Q e o f M p) :
    ∃ a, Aligned Q e a ∧ ¬ SameRow Q a o := by
  obtain ⟨sym,m,oe,q,_,s,_⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have read := (pmx_contact sym step q).2 _ _ oe
  rcases step.2.2 _ _ oe with hit|⟨t,rt,et⟩
  · exact ⟨e,rw_align (.inl rfl),fun row =>
      read.mp hit e (.inl rfl) ((row e).mpr hit)⟩
  exact ⟨t,rw_align rt,fun row => read.mp ((row e).mp (sym _ _ et)) t rt et⟩

/-- One edge supplies a paired action taking e to p. Its partner
    takes p off the reference row, separating the adjoint reading. -/
theorem ce_phase (w : ce_raw Q e o f M p) :
    ∃ P T q, sc_pair Q P T ∧ P e p ∧ T q e ∧ ¬ SameRow Q p q := by
  obtain ⟨a,al,live⟩ := ce_active w
  obtain ⟨H,J,_,h,_,_,b,_,d,j,V,W,v,eb,_,pd,bp,_,dj,ne⟩ :=
    (w.2.2.2.2.2.2 a al).resolve_left live
  have r := sc_join (sc_swap w.1 (ce_exact w (pmv_join h h))) (ce_exact w v)
  obtain ⟨q,qe⟩ := r.2.1.2.1 e
  have pj : Chain (Chain H H) W p j := ⟨d,pd,dj⟩
  exact ⟨_,_,q,r,⟨b,eb,bp⟩,qe,fun row => ne ((ge_rows (sc_swap w.1 r) pj qe).mp row)⟩

/-- V after B takes e to p, so it agrees with the same P in every
    trial. The local edge gives agreement of the two orders of V
    and A at B e. Precomposing by B propagates this agreement to
    every input. Equal output rows admit one common enlargement U. -/
theorem ce_path {W : X → X → Prop} (w : ce_raw Q e o f M p)
    (r : sc_pair Q P T) (ep : P e p)
    (sat : ∀ x y z, P x y → SameRow Q y z → U x z)
    (h : sc_pair Q A B) (ea : A e a) (v : sc_pair Q V W)
    (eb : B e b) (bc : A b c) (pd : A p d) (bp : V b p) (cd : V c d) :
    op_path U A B e a := by
  have back := sc_swap w.1 h
  have same := ce_agree w r (sc_join back v) ep ⟨b,eb,bp⟩
  have cross := ce_agree w (sc_join back (sc_join h v)) (sc_join back (sc_join v h))
    ⟨b,eb,c,bc,cd⟩ ⟨b,eb,p,bp,pd⟩
  obtain ⟨x,xe⟩ := back.1.2.1 e
  obtain ⟨z,za⟩ := back.1.2.1 a
  obtain ⟨y,ey⟩ := v.1.1 e
  obtain ⟨u,au⟩ := v.1.1 a
  obtain ⟨t,yt⟩ := h.1.1 y
  obtain ⟨i,xi⟩ := r.1.1 x
  obtain ⟨k,zk⟩ := r.1.1 z
  have ut := cross x u t ⟨e,xe,a,ea,au⟩ ⟨e,xe,y,ey,yt⟩
  exact ⟨x,y,z,t,xe,sat _ _ _ xi (same x i y xi ⟨e,xe,ey⟩),yt,za,
    sat _ _ _ zk (am_trans (same z k u zk ⟨a,za,au⟩) ut)⟩

theorem ce_restore (w : ce_raw Q e o f M p) : ∃ P, il_raw Q e o f M P := by
  obtain ⟨P,T,q,r,ep,qe,ne⟩ := ce_phase w
  obtain ⟨U,u,sat⟩ := ge_saturate r
  refine ⟨U,w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,
    ⟨T,p,q,pmv_of u,sat _ _ _ ep am_refl,qe,ne⟩,?_⟩
  intro a al
  rcases w.2.2.2.2.2.2 a al with row|⟨H,J,i,h,ei,ia,b,c,d,_,V,W,v,eb,bc,pd,bp,cd,_⟩
  · exact .inl row
  exact .inr ⟨H,J,i,h,ei,ia,ce_path w r ep sat (ce_exact w (pmv_join h h))
    ⟨i,ei,ia⟩ (ce_exact w v) eb bc pd bp cd⟩

/-- Starting from the old action, each trial takes V to be P
    after the reversed B, enlarged by equal output rows. -/
theorem ce_reduce (w : il_raw Q e o f M P) : ∃ p, ce_raw Q e o f M p := by
  obtain ⟨_,_,raw⟩ := il_turn w
  obtain ⟨⟨T,p,q,m,ep,qe,ne⟩,grid⟩ := w.2.2.2.2.2.2
  have r := il_raw_exact w m
  obtain ⟨j,pj⟩ := r.2.1.1 p
  have je : ¬ SameRow Q j e := fun row => ne ((ge_rows (sc_swap w.1 r) pj qe).mpr row)
  refine ⟨p,w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,?_⟩
  intro a al
  rcases grid a al with row|⟨H,J,i,h,ei,ia,_⟩
  · exact .inl row
  have s := il_raw_exact w (pmv_join h h)
  obtain ⟨V,v,sat⟩ := ge_saturate (sc_join (rb_shift_back (sc_swap w.1 s)) r)
  obtain ⟨b,eb⟩ := s.2.1.1 e
  obtain ⟨c,bc⟩ := s.1.1 b
  obtain ⟨d,pd⟩ := s.1.1 p
  obtain ⟨x,xc⟩ := s.2.1.2.1 c
  obtain ⟨y,xy⟩ := r.1.1 x
  exact .inr ⟨H,J,i,h,ei,ia,b,c,d,j,V,_,pmv_of v,eb,bc,pd,
    sat b p p ⟨e,eb,ep⟩ am_refl,
    sat c y d ⟨x,xc,xy⟩ (dc_cross raw s bc xc xy eb ep pd),⟨p,pd,pj⟩,je⟩

theorem ce_iff : (∃ p, ce_raw Q e o f M p) ↔ ∃ P, il_raw Q e o f M P :=
  ⟨fun ⟨_,w⟩ => ce_restore w,fun ⟨_,w⟩ => ce_reduce w⟩

/- 2. Equivalence of the contact conditions -/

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

theorem ce_record {Z : Prop} :
    (∃ e K L, rax_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      edgeReturn Q ∧ Z :=
  ixc_record.trans ⟨fun h => ⟨ce_previous.mpr h.1,h.2⟩,fun h => ⟨ce_previous.mp h.1,h.2⟩⟩

/- 3. Positive cube roots from arbitrary cube roots -/

/-- On rows the graph specifies a particular base, unlike the column image. -/
def cq_cube (Q : X → X → Prop) (e o x a : X) :=
  ∃ y, am_mul Q e o x x y ∧ am_mul Q e o x y a

theorem cq_axis (w : rw_marked Q e o f M D P) (p : ro_positive Q e o x) : Aligned Q e x :=
  am_star_axis w (ro_self w p.1)

theorem cq_eval (w : rw_marked Q e o f M D P) (p : ro_positive Q e o x) :
    ∃ a, cq_cube Q e o x a := by
  obtain ⟨s,xs,_⟩ := am_total w (cq_axis w p) x
  obtain ⟨a,xa,_⟩ := am_total w (cq_axis w p) s
  exact ⟨a,s,xs,xa⟩

theorem cq_one : cq_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩

theorem cq_pos (w : rw_marked Q e o f M D P) (px : ro_positive Q e o x)
    (h : cq_cube Q e o x a) : ro_positive Q e o a := by
  obtain ⟨_,xx,xa⟩ := h
  exact ro_times w px (ro_times w px px xx) xa

theorem cq_agree (w : rw_marked Q e o f M D P)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b) (r : SameRow Q x y) :
    SameRow Q a b := by
  obtain ⟨_,xx,xa⟩ := h
  obtain ⟨_,yy,yb⟩ := k
  exact am_congr w xa yb r (am_congr w xx yy r r)

theorem cq_mul_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (pb : ro_positive Q e o b)
    (xy : ro_less Q e o x y) (ab : ro_less Q e o a b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    ro_less Q e o u v := by
  obtain ⟨z,xb,_⟩ := am_total w (cq_axis w px) b
  have rb := cq_axis w pb
  exact ro_trans w ((ro_dilate w px xa xb).mp ab)
    ((ro_dilate w pb (ah_reverse w rb xb) (ah_reverse w rb yb)).mp xy)

theorem cq_strict (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xy : ro_less Q e o x y) : ro_less Q e o a b := by
  obtain ⟨_,xx,xa⟩ := h
  obtain ⟨_,yy,yb⟩ := k
  exact cq_mul_lt w px (ro_times w py py yy) xy (cq_mul_lt w px py xy xy xx yy) xa yb

theorem cq_sqrt (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    ∃ x, ro_positive Q e o x ∧ am_mul Q e o x x a := by
  obtain ⟨x,s,xx,_⟩ := ro_root w pa.1
  exact ⟨x,⟨s,fun r => pa.2 ((am_zero w xx).mpr (.inl r))⟩,xx⟩

theorem cq_equal_squares (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (aa : am_mul Q e o a a c) (bb : am_mul Q e o b b c) : SameRow Q a b := by
  rcases rr_square_split w aa bb with r|s
  · exact r
  exact False.elim (pa.2 (ro_proper w pa.1 pb.1 s).1)

/-- A possibly nonreal cube root of a positive row supplies a positive
    root. Its modulus is the positive square root of the norm. -/
theorem cq_modulus (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    pz_cube Q e o a ↔ ∃ x, ro_positive Q e o x ∧ cq_cube Q e o x a := by
  constructor
  · rintro ⟨z,s,zz,zs⟩
    have rz := ad_axis w zz
    obtain ⟨v,rv,zv,_,_⟩ := am_star_total w rz
    obtain ⟨t,vv,_⟩ := am_total w rv v
    obtain ⟨b,vt,_⟩ := am_total w rv t
    have st := am_anti w zv zv zz vv
    have ab := am_anti w st zv (ah_reverse w (am_closed w zz rz) zs) vt
    have va := am_move w vt am_refl am_refl (am_star_congr w ab (ro_self w pa.1) am_refl)
    obtain ⟨m,zm,_⟩ := am_total w rz v
    have nz : ¬ SameRow Q z o := fun r => pa.2 ((am_zero w zs).mpr (.inl r))
    have nv : ¬ SameRow Q v o := fun r => pa.2 ((am_zero w va).mpr (.inl r))
    have pm : ro_positive Q e o m := ⟨rr_norm w zv zm,aq_live w zm nz nv⟩
    obtain ⟨x,px,xx⟩ := cq_sqrt w pm
    obtain ⟨b,xb,_⟩ := am_total w (cq_axis w px) m
    obtain ⟨p,mm,_⟩ := am_total w (cq_axis w pm) m
    obtain ⟨c,aa,_⟩ := am_total w (cq_axis w pa) a
    obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
    obtain ⟨u,de⟩ := (an_group w).reversible.total d e
    have pz := rpow_succ (rpow_succ (rpow_one w rz) ee zz) de zs
    have pv := rpow_succ (rpow_succ (rpow_one w rv) ee vv) de va
    have pc := (rpow_product w zm pz pv).mpr aa
    have mc := (rpow_step w (rpow_succ (rpow_one w (cq_axis w pm)) ee mm) de).mp pc
    have bb := rr_square_product w xx mm xb mc
    have ba := cq_equal_squares w (ro_times w px pm xb) pa bb aa
    exact ⟨x,px,m,xx,am_move w xb am_refl am_refl ba⟩
  rintro ⟨x,_,hx⟩
  exact ⟨x,hx⟩

/- 4. Fourth roots improve both lower and upper estimates -/

theorem cq_four_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    ro_less Q e o u v ↔ ro_less Q e o x y := by
  constructor
  · intro uv
    rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
    · exact False.elim (ro_strict w uv (am_congr w xa yb r (cq_agree w h k r)))
    · exact lt
    exact False.elim (ro_reverse w uv
      (cq_mul_lt w py (cq_pos w px h) gt (cq_strict w py px k h gt) yb xa))
  exact fun xy => cq_mul_lt w px (cq_pos w py k) xy (cq_strict w px py h k xy) xa yb

/-- The fourth root y of x d is obtained by two positive square roots.
    It cannot cross the desired cube root, even when that root is absent. -/
theorem cq_step (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x)
    (h : cq_cube Q e o x a) :
    ∃ y b, ro_positive Q e o y ∧ cq_cube Q e o y b ∧
      (ro_less Q e o a d → ro_less Q e o x y ∧ ro_less Q e o b d) ∧
      (ro_less Q e o d a → ro_less Q e o y x ∧ ro_less Q e o d b) := by
  obtain ⟨v,xd,_⟩ := am_total w (cq_axis w px) d
  obtain ⟨t,pt,tt⟩ := cq_sqrt w (ro_times w px pd xd)
  obtain ⟨y,py,yy⟩ := cq_sqrt w pt
  obtain ⟨b,yt,_⟩ := am_total w (cq_axis w py) t
  obtain ⟨z,yb,_⟩ := am_total w (cq_axis w py) b
  have k : cq_cube Q e o y b := ⟨t,yy,yt⟩
  have yv := am_move w yb am_refl am_refl (am_rev (am_assoc w yy yt tt yb))
  obtain ⟨u,xa,_⟩ := am_total w (cq_axis w px) a
  obtain ⟨r,yd,_⟩ := am_total w (cq_axis w py) d
  have dx := ah_reverse w (cq_axis w pd) xd
  have dy := ah_reverse w (cq_axis w pd) yd
  refine ⟨y,b,py,k,?_,?_⟩
  · intro ad
    have xy := (cq_four_lt w px py h k xa yv).mp ((ro_dilate w px xa xd).mp ad)
    exact ⟨xy,(ro_dilate w py yv yd).mpr ((ro_dilate w pd dx dy).mp xy)⟩
  intro da
  have yx := (cq_four_lt w py px k h yv xa).mp ((ro_dilate w px xd xa).mp da)
  exact ⟨yx,(ro_dilate w py yd yv).mpr ((ro_dilate w pd dy dx).mp yx)⟩

/-- If x is above one then its cube is above x. Below one the order reverses. -/
theorem cq_grow (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (h : cq_cube Q e o x a) :
    (ro_less Q e o e x → ro_less Q e o x a) ∧
    (ro_less Q e o x e → ro_less Q e o a x) := by
  obtain ⟨t,xx,xt⟩ := h
  have xe := am_one_right w (cq_axis w px)
  constructor
  · exact fun ex => (ro_dilate w px xe xt).mp (ro_trans w ex ((ro_dilate w px xe xx).mp ex))
  exact fun hx => (ro_dilate w px xt xe).mp (ro_trans w ((ro_dilate w px xx xe).mp hx) hx)

/- 5. The order characterization on fixed rows -/

/-- Positive members of the real line whose cube is at most d. -/
def cq_cut (Q : X → X → Prop) (e o d x : X) :=
  ro_positive Q e o x ∧ ∃ a, cq_cube Q e o x a ∧ ¬ ro_less Q e o d a

/-- The quantifiers for upper bounds and leastness include all fixed rows. -/
def cq_upper (Q : X → X → Prop) (e o : X) (S : X → Prop) (s : X) :=
  am_star Q e o s s ∧ ∀ x, S x → ¬ ro_less Q e o s x

def cq_lub (Q : X → X → Prop) (e o : X) (S : X → Prop) (s : X) :=
  cq_upper Q e o S s ∧ ∀ t, cq_upper Q e o S t → ¬ ro_less Q e o t s

theorem cq_names (w : rw_marked Q e o f M D P)
    (h : cq_cut Q e o d x) (r : SameRow Q x y) : cq_cut Q e o d y := by
  obtain ⟨px,a,⟨t,xx,xt⟩,ha⟩ := h
  exact ⟨ro_pos_transfer w px r,a,⟨t,am_move w xx r r am_refl,am_move w xt r am_refl am_refl⟩,ha⟩

theorem cq_decide (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d)
    (sx : am_star Q e o x x) : cq_cut Q e o d x ∨ ¬ cq_cut Q e o d x := by
  rcases ro_total w am_star_zero sx with eq|lt|gt
  · exact .inr (fun h => h.1.2 (am_rev eq))
  · have px := (ro_pos_iff w).mpr lt
    obtain ⟨a,xa⟩ := cq_eval w px
    rcases ro_total w (ro_self w pd.1) (ro_self w (cq_pos w px xa).1) with r|p|q
    · exact .inl ⟨px,a,xa,fun l => ro_strict w l r⟩
    · exact .inr (fun ⟨_,_,xb,h⟩ => h (ro_lt_rows w p am_refl (cq_agree w xa xb am_refl)))
    exact .inl ⟨px,a,xa,ro_reverse w q⟩
  exact .inr (fun h => ro_reverse w gt ((ro_pos_iff w).mp h.1))

theorem cq_cap (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x)
    (xa : cq_cube Q e o x a) (da : ¬ ro_less Q e o a d) :
    cq_upper Q e o (cq_cut Q e o d) x := by
  refine ⟨ro_self w px.1,?_⟩
  rintro y ⟨py,b,yb,h⟩ xy
  have ab := cq_strict w px py xa yb xy
  rcases ro_total w (ro_self w (cq_pos w px xa).1) (ro_self w pd.1) with r|lt|gt
  · exact h (ro_lt_rows w ab r am_refl)
  · exact da lt
  exact h (ro_trans w gt ab)

theorem cq_bounds (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    (∃ x, cq_cut Q e o d x) ∧ ∃ s, cq_upper Q e o (cq_cut Q e o d) s := by
  have pe := ro_unit w
  obtain ⟨a,da⟩ := cq_eval w pd
  rcases ro_total w am_star_one (ro_self w pd.1) with r|lt|gt
  · exact ⟨⟨e,pe,e,cq_one,fun h => ro_strict w h (am_rev r)⟩,
      e,cq_cap w pd pe cq_one (fun h => ro_strict w h r)⟩
  · exact ⟨⟨e,pe,e,cq_one,ro_reverse w lt⟩,
      d,cq_cap w pd pd da (ro_reverse w ((cq_grow w pd da).1 lt))⟩
  exact ⟨⟨d,pd,a,da,ro_reverse w ((cq_grow w pd da).2 gt)⟩,
    e,cq_cap w pd pe cq_one (ro_reverse w gt)⟩

theorem cq_cap_pos (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d)
    (h : cq_upper Q e o (cq_cut Q e o d) s) : ro_positive Q e o s := by
  obtain ⟨x,hx⟩ := (cq_bounds w pd).1
  rcases ro_total w (ro_self w hx.1.1) h.1 with r|lt|gt
  · exact ro_pos_transfer w hx.1 r
  · exact (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp hx.1) lt)
  exact False.elim (h.2 _ hx gt)

/-- In particular a least upper bound is attained. There is no
    intermediate value theorem or completeness principle in the proof. -/
theorem cq_lub_iff (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    cq_lub Q e o (cq_cut Q e o d) x ↔ ro_positive Q e o x ∧ cq_cube Q e o x d := by
  constructor
  · rintro ⟨cap,least⟩
    have px := cq_cap_pos w pd cap
    obtain ⟨a,xa⟩ := cq_eval w px
    obtain ⟨y,b,py,yb,up,down⟩ := cq_step w pd px xa
    rcases ro_total w (ro_self w (cq_pos w px xa).1) (ro_self w pd.1) with r|lt|gt
    · obtain ⟨t,xx,xt⟩ := xa
      exact ⟨px,t,xx,am_move w xt am_refl am_refl r⟩
    · obtain ⟨xy,bd⟩ := up lt
      exact False.elim (cap.2 y ⟨py,b,yb,ro_reverse w bd⟩ xy)
    obtain ⟨yx,db⟩ := down gt
    exact False.elim (least y (cq_cap w pd py yb (ro_reverse w db)) yx)
  rintro ⟨px,h⟩
  have irr : ¬ ro_less Q e o d d := fun l => ro_strict w l am_refl
  exact ⟨cq_cap w pd px h irr,fun _ u => u.2 x ⟨px,d,h,irr⟩⟩

/- 6. Testing both readings and two strengths of completeness -/

open Concise.ContactInput

/-- Every positive target gives a bounded, inhabited class of real rows,
    stable under changes of name and decidable on the real line. -/
def cq_regular (Q : X → X → Prop) (e o : X) (S : X → Prop) :=
  (∀ x, S x → am_star Q e o x x) ∧ (∀ x y, S x → SameRow Q x y → S y) ∧
  (∀ x, am_star Q e o x x → S x ∨ ¬ S x) ∧
  (∃ x, S x) ∧ ∃ s, cq_upper Q e o S s

theorem cq_regular_cut (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    cq_regular Q e o (cq_cut Q e o d) :=
  ⟨fun _ h => ro_self w h.1.1,fun _ _ => cq_names w,fun _ => cq_decide w pd,cq_bounds w pd⟩

theorem cq_root (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    (∃ s, cq_lub Q e o (cq_cut Q e o d) s) ↔ pz_cube Q e o d :=
  Iff.trans ⟨fun ⟨_,h⟩ => ⟨_,(cq_lub_iff w pd).mp h⟩,
    fun ⟨_,h⟩ => ⟨_,(cq_lub_iff w pd).mpr h⟩⟩ (cq_modulus w pd).symm

/-- Either unit column detects exactly the same order gap. -/
theorem cq_column (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (pd : ro_positive Q e o d) :
    let S := cq_cut Q e o d
    cq_regular Q e o S ∧
      (∀ s, cq_lub Q e o S s ↔ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
      ((∃ x, K x e d) ↔ ∃ s, cq_lub Q e o S s) ∧
      ((∃ x, L x e d) ↔ ∃ s, cq_lub Q e o S s) :=
  ⟨cq_regular_cut w pd,fun _ => cq_lub_iff w pd,
    (pz_column w r).trans (cq_root w pd).symm,(pz_partner_column w r).trans (cq_root w pd).symm⟩

theorem cq_double (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    tx_root Q e o ↔ ∃ s, cq_lub Q e o (cq_cut Q e o d) s := by
  have pe := ro_unit w
  apply Iff.trans _ (cq_root w (ro_rise w pe.1 pe ee)).symm
  constructor
  · rintro ⟨a,x,y,ea,xx,xy⟩
    have ad := (an_group w).single ea ee
    exact ⟨x,y,xx,am_move w xy am_refl am_refl ad⟩
  rintro ⟨x,y,xx,xy⟩
  exact ⟨d,x,y,ee,xx,xy⟩

/-- Two different strengths of the supremum property. Both are tested
    as propositions. Neither is assumed in the recovery. -/
def cq_decided (Q : X → X → Prop) (e o : X) :=
  ∀ S, cq_regular Q e o S → ∃ s, cq_lub Q e o S s

def cq_complete (Q : X → X → Prop) (e o : X) :=
  ∀ S : X → Prop, (∀ x, S x → am_star Q e o x x) →
    (∃ x, S x) → (∃ s, cq_upper Q e o S s) → ∃ s, cq_lub Q e o S s

theorem cq_restrict (h : cq_complete Q e o) : cq_decided Q e o :=
  fun S r => h S r.1 r.2.2.2.1 r.2.2.2.2

theorem cq_binary (w : rw_marked Q e o f M D P) (h : cq_complete Q e o) (Z : Prop) :
    ¬ Z ∨ ¬ ¬ Z := by
  let S := fun x => SameRow Q x o ∨ Z ∧ SameRow Q x e
  have pe := (ro_pos_iff w).mp (ro_unit w)
  have re : ∀ x, S x → am_star Q e o x x := by
    rintro x (r|⟨_,r⟩)
    · exact am_star_move w am_star_zero (am_rev r) (am_rev r)
    exact am_star_move w am_star_one (am_rev r) (am_rev r)
  have up : cq_upper Q e o S e := by
    refine ⟨am_star_one,?_⟩
    rintro x (r|⟨_,r⟩) l
    · exact ro_reverse w pe (ro_lt_rows w l am_refl r)
    exact ro_strict w l (am_rev r)
  obtain ⟨s,cap,least⟩ := h S re ⟨o,.inl am_refl⟩ ⟨e,up⟩
  rcases ro_total w am_star_zero cap.1 with r|lt|gt
  · exact .inl (fun z => cap.2 e (.inr ⟨z,am_refl⟩) (ro_lt_rows w pe r am_refl))
  · refine .inr (fun nz => least o ⟨am_star_zero,?_⟩ lt)
    rintro x (r|⟨z,_⟩) l
    · exact ro_strict w l (am_rev r)
    exact nz z
  exact False.elim (cap.2 o (.inl am_refl) gt)

/- 7. Transferring the order and its least upper bounds -/

variable {plus minus times : Y → Y → Y}

/-- The other presentation is just a type and operations. Test its order
    by a nonzero square increment, with no imported order or field laws. -/
def cq_inc (O : Y) (plus times : Y → Y → Y) (A B : Y) :=
  ∃ Z, times Z Z ≠ O ∧ plus A (times Z Z) = B

def cq_bound (R : Y → Y → Prop) (T : Y → Prop) (B : Y) :=
  ∀ A, T A → ¬ R B A

def cq_sup (R : Y → Y → Prop) (T : Y → Prop) (B : Y) :=
  cq_bound R T B ∧ ∀ A, cq_bound R T A → ¬ R A B

def cq_whole (R : Y → Y → Prop) :=
  ∀ T : Y → Prop, (∃ A, T A) → (∃ B, cq_bound R T B) → ∃ B, cq_sup R T B

theorem cq_order (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) {A B : Y} (fx : F x A) (fy : F y B) :
    ro_less Q e o x y ↔ cq_inc O plus times A B := by
  obtain ⟨fo,_,front,back,real,op⟩ := h
  constructor
  · rintro ⟨a,⟨⟨z,sz,zz⟩,nz⟩,xa⟩
    obtain ⟨Z,fz⟩ := front _ ((tn_real w am_refl).mpr sz)
    have fa := (op _ _ _ _ fz fz).2.2.2 _ zz
    exact ⟨Z,fun r => nz ((op _ _ _ _ fa fo).1.mpr r),
      (op _ _ _ _ ((op _ _ _ _ fx fa).2.1 _ xa) fy).1.mp am_refl⟩
  rintro ⟨Z,nz,eq⟩
  obtain ⟨z,fz⟩ := back Z
  have sz := (tn_real w am_refl).mp (real _ _ fz)
  obtain ⟨a,zz,_⟩ := am_total w (am_star_axis w sz) z
  have fa := (op _ _ _ _ fz fz).2.2.2 _ zz
  obtain ⟨u,xu⟩ := (an_group w).reversible.total x a
  have uy := (op _ _ _ _ ((op _ _ _ _ fx fa).2.1 _ xu) fy).1.mpr eq
  exact ⟨a,⟨⟨z,sz,zz⟩,fun r => nz ((op _ _ _ _ fa fo).1.mp r)⟩,
    (ag_rows w am_refl am_refl uy).mp xu⟩

/-- An arithmetic comparison carries bounds and least bounds in both
    directions. The two predicates need only cover each other under F. -/
theorem cq_bounds_match (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) {T : Y → Prop}
    (left : ∀ x, S x → ∃ A, T A ∧ F x A) (right : ∀ A, T A → ∃ x, S x ∧ F x A)
    {A : Y} (fx : F x A) :
    (cq_upper Q e o S x ↔ cq_bound (cq_inc O plus times) T A) ∧
    (cq_lub Q e o S x ↔ cq_sup (cq_inc O plus times) T A) := by
  have bound {y : X} {B : Y} (fy : F y B) :
      cq_upper Q e o S y ↔ cq_bound (cq_inc O plus times) T B := by
    constructor
    · intro u C t l
      obtain ⟨z,sz,fz⟩ := right C t
      exact u.2 _ sz ((cq_order w h fy fz).mpr l)
    intro u
    refine ⟨(tn_real w am_refl).mp (h.2.2.2.2.1 _ _ fy),?_⟩
    intro z sz l
    obtain ⟨C,t,fz⟩ := left z sz
    exact u _ t ((cq_order w h fy fz).mp l)
  refine ⟨bound fx,?_⟩
  constructor
  · rintro ⟨u,v⟩
    refine ⟨(bound fx).mp u,?_⟩
    intro B b l
    obtain ⟨y,fy⟩ := h.2.2.2.1 B
    exact v _ ((bound fy).mpr b) ((cq_order w h fy fx).mpr l)
  rintro ⟨u,v⟩
  refine ⟨(bound fx).mpr u,?_⟩
  intro y b l
  obtain ⟨B,fy⟩ := h.2.2.1 y ((tn_real w am_refl).mpr b.1)
  exact v _ ((bound fy).mp b) ((cq_order w h fy fx).mp l)

/-- This theorem compares a property of presentations in a common
    language. It makes no assumption that either presentation is complete. -/
theorem cq_transfer (w : rw_marked Q e o f M D P)
    (h : pz_real Q e o O E plus minus times F) :
    cq_complete Q e o ↔ cq_whole (cq_inc O plus times) := by
  have front : ∀ x, am_star Q e o x x → ∃ A, F x A :=
    fun _ sx => h.2.2.1 _ ((tn_real w am_refl).mpr sx)
  have back := h.2.2.2.1
  constructor
  · rintro all T ⟨A,t⟩ ⟨B,b⟩
    let U := fun x => ∃ C, T C ∧ F x C
    have left : ∀ x, U x → ∃ C, T C ∧ F x C := fun _ u => u
    have right : ∀ C, T C → ∃ x, U x ∧ F x C := by
      intro C u
      obtain ⟨x,fx⟩ := back C
      exact ⟨x,⟨C,u,fx⟩,fx⟩
    have re : ∀ x, U x → am_star Q e o x x := by
      rintro x ⟨C,_,fx⟩
      exact (tn_real w am_refl).mp (h.2.2.2.2.1 _ _ fx)
    obtain ⟨x,u,_⟩ := right _ t
    obtain ⟨y,fy⟩ := back B
    obtain ⟨z,s⟩ := all U re ⟨x,u⟩ ⟨y,(cq_bounds_match w h left right fy).1.mpr b⟩
    obtain ⟨C,fz⟩ := front z s.1.1
    exact ⟨C,(cq_bounds_match w h left right fz).2.mp s⟩
  rintro all U re ⟨x,u⟩ ⟨y,b⟩
  let T := fun A => ∃ z, U z ∧ F z A
  have left : ∀ z, U z → ∃ A, T A ∧ F z A := by
    intro z v
    obtain ⟨A,fz⟩ := front _ (re z v)
    exact ⟨A,⟨z,v,fz⟩,fz⟩
  have right : ∀ A, T A → ∃ z, U z ∧ F z A := fun _ t => t
  obtain ⟨A,t,_⟩ := left _ u
  obtain ⟨B,fy⟩ := front _ b.1
  obtain ⟨C,s⟩ := all T ⟨A,t⟩ ⟨B,(cq_bounds_match w h left right fy).1.mp b⟩
  obtain ⟨z,fz⟩ := back C
  exact ⟨z,(cq_bounds_match w h left right fz).2.mpr s⟩

/- 8. Recording on the original and recovered presentations -/

open Concise.ContactInput

/-- For a given presentation of a recovered solution, the arithmetic
    comparisons in this statement are quantified tests. -/
def cq_findings (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ d, ro_positive Q e o d →
    let S := cq_cut Q e o d
    cq_regular Q e o S ∧
      (∀ s, cq_lub Q e o S s ↔ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
      ((∃ x, K x e d) ↔ ∃ s, cq_lub Q e o S s) ∧
      ((∃ x, L x e d) ↔ ∃ s, cq_lub Q e o S s)) ∧
  (cq_complete Q e o → ∀ Z : Prop, ¬ Z ∨ ¬ ¬ Z) ∧
  ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y) (F : X → Y → Prop),
    pz_real Q e o O E plus minus times F →
      (cq_complete Q e o ↔ cq_whole (cq_inc O plus times))

theorem cq_readings (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L) :
    cq_findings Q e o K L :=
  ⟨fun _ => cq_column w r,cq_binary w,fun _ _ _ _ _ _ _ => cq_transfer w⟩

/-- The same solution carries the new contact sentence, its return, the
    order test on both presentations, and the rule for reading a record. -/
theorem cq_return (h : edgeReturn Q) :
    let N := tl_missing (translateAll Q)
    ∃ e o i n K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings N e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      ∀ T, pure_chain K L
        (edgeReturn Q ∧ (edgeReturn Q ↔ rows Q) ∧ Equivalent Q N ∧ edgeReturn N ∧
          tn_components Q e o ∧ pz_description Q e o i K L ∧
          cq_findings Q e o K L ∧ cq_findings N e o K L ∧
          (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,o,f,M,D,i,n,w,en,ii,_⟩ := ixc_operators (ce_previous.mp h)
  obtain ⟨d,again,_⟩ := tl_repeat (ce_rows.mp h)
  have r := tl_pair w
  have b := tl_again w d r
  have s := au_build w
  exact ⟨e,o,i,n,_,_,rax_solution_iff.mpr s,r,b,en,ii,
    au_register _ ⟨h,ce_rows,d,ce_rows.mpr again,tn_build w,pz_build w en ii r,
      cq_readings w r,cq_readings (au_marked d w) b,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

/-- A missing doubled unit rules out every arithmetical comparison
    with a reference satisfying the indicated supremum property. -/
theorem cq_exclude (w : rw_marked Q e o f M D P) (miss : ¬ tx_root Q e o) :
    ¬ cq_decided Q e o ∧ ¬ cq_complete Q e o ∧
      ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y),
        cq_whole (cq_inc O plus times) → ¬ ∃ F, pz_real Q e o O E plus minus times F := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have bad : ¬ cq_decided Q e o :=
    fun h => miss ((cq_double w ee).mpr (h _ (cq_regular_cut w (ro_rise w pe.1 pe ee))))
  have gap : ¬ cq_complete Q e o := fun h => bad (cq_restrict h)
  exact ⟨bad,gap,fun _ _ _ _ _ _ c ⟨_,r⟩ => gap ((cq_transfer w r).mpr c)⟩

/- 9. Two solutions distinguished by one bounded set -/

open Concise.ContactInput

/-- Here the order gap, its bound, the column test, and exclusion of a
    complete real comparison are proved together in a single solution. -/
theorem cq_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop),
      edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      IntrinsicSum Q e e d ∧ tn_components Q e o ∧
      pure_record K (pure_record L (edgeReturn Q ∧ cq_findings Q e o K L ∧
        cq_regular Q e o (cq_cut Q e o d) ∧
        (¬ ∃ s, cq_lub Q e o (cq_cut Q e o d) s) ∧
        (¬ ∃ x, K x e d) ∧ (¬ ∃ x, L x e d) ∧
        ¬ cq_decided Q e o ∧ ¬ cq_complete Q e o ∧
        ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y),
          cq_whole (cq_inc O plus times) → ¬ ∃ F, pz_real Q e o O E plus minus times F)) := by
  obtain ⟨X,_,Q,_,e,o,_,_,_,_,_,_,_,_,_,_,w,_,miss,_⟩ := tx_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have r := tl_pair w
  have s := au_build w
  have h := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  obtain ⟨reg,_,k,l⟩ := cq_column w r (ro_rise w pe.1 pe ee)
  have bad : ¬ ∃ x, cq_lub Q e o (cq_cut Q e o d) x := fun a => miss ((cq_double w ee).mpr a)
  exact ⟨X,Q,e,o,d,_,_,h,rax_solution_iff.mpr s,r,ee,tn_build w,
    (au_both s).mpr ⟨h,cq_readings w r,reg,bad,fun z => bad (k.mp z),
      fun z => bad (l.mp z),cq_exclude w miss⟩⟩

/-- In another solution the same test is passed. This concerns only
    the one explicit cut at the doubled unit. -/
theorem cq_attained :
    ∃ (X : Type) (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop),
      edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      IntrinsicSum Q e e d ∧ tn_components Q e o ∧
      pure_record K (pure_record L (edgeReturn Q ∧ cq_findings Q e o K L ∧
        cq_regular Q e o (cq_cut Q e o d) ∧
        (∃ s, cq_lub Q e o (cq_cut Q e o d) s) ∧
        (∃ x, K x e d) ∧ ∃ x, L x e d)) := by
  obtain ⟨_,X,_,Q,_,_,_,_,_,_,e,o,_,_,_,_,_,w,_,hit⟩ := tx_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have r := tl_pair w
  have s := au_build w
  have h := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  obtain ⟨reg,_,k,l⟩ := cq_column w r (ro_rise w pe.1 pe ee)
  have sup := (cq_double w ee).mp hit
  exact ⟨X,Q,e,o,d,_,_,h,rax_solution_iff.mpr s,r,ee,tn_build w,
    (au_both s).mpr ⟨h,cq_readings w r,reg,sup,k.mpr sup,l.mpr sup⟩⟩

#print axioms cq_regular
#print axioms cq_regular_cut
#print axioms cq_root
#print axioms cq_column
#print axioms cq_double
#print axioms cq_decided
#print axioms cq_complete
#print axioms cq_restrict
#print axioms cq_binary
#print axioms cq_inc
#print axioms cq_bound
#print axioms cq_sup
#print axioms cq_whole
#print axioms cq_order
#print axioms cq_bounds_match
#print axioms cq_transfer
#print axioms cq_cube
#print axioms cq_axis
#print axioms cq_eval
#print axioms cq_one
#print axioms cq_pos
#print axioms cq_agree
#print axioms cq_mul_lt
#print axioms cq_strict
#print axioms cq_sqrt
#print axioms cq_equal_squares
#print axioms cq_modulus
#print axioms cq_cut
#print axioms cq_upper
#print axioms cq_lub
#print axioms cq_names
#print axioms cq_decide
#print axioms cq_cap
#print axioms cq_bounds
#print axioms cq_cap_pos
#print axioms cq_lub_iff
#print axioms ce_grid
#print axioms ce_raw
#print axioms ce_axes
#print axioms ce_exact
#print axioms ce_agree
#print axioms ce_active
#print axioms ce_phase
#print axioms ce_path
#print axioms ce_restore
#print axioms ce_reduce
#print axioms ce_iff
#print axioms ce_literal
#print axioms ce_previous
#print axioms ce_rows
#print axioms ce_record
#print axioms cq_gap
#print axioms cq_attained
#print axioms cq_findings
#print axioms cq_readings
#print axioms cq_return
#print axioms cq_exclude
#print axioms cq_four_lt
#print axioms cq_step
#print axioms cq_grow

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
