import InterReturn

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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
