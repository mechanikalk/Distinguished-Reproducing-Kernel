import ReturnOrderCalibration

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

/-- Oriented area in the recovered frame. The coordinate readings and
    both products may use any representatives of their rows. -/
def wa (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a b c d p q, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
    ap_value Q e o y e c ∧ ap_value Q e o y f d ∧
    am_mul Q e o a d p ∧ am_mul Q e o b c q ∧ IntrinsicSum Q z q p

theorem wa_total (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ z, wa Q e f o x y z := by
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨c,yc,_⟩ := ap_total w y e
  obtain ⟨d,yd,_⟩ := ap_total w y f
  obtain ⟨p,ad,_⟩ := am_total w xa.1 d
  obtain ⟨q,bc,_⟩ := am_total w xb.1 c
  obtain ⟨z,_,zq,_⟩ := ah_subtract w (am_closed w ad yd.1) (am_closed w bc yc.1)
  exact ⟨z,a,b,c,d,p,q,xa,xb,yc,yd,ad,bc,zq⟩

theorem wa_unique (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) (k : wa Q e f o x y b) : SameRow Q a b := by
  obtain ⟨_,_,_,_,_,_,xa,xb,yc,yd,ad,bc,s⟩ := h
  obtain ⟨_,_,_,_,_,_,xi,xj,yk,yl,il,jk,t⟩ := k
  have p := am_congr w ad il (ap_unique w xa xi) (ap_unique w yd yl)
  have q := am_congr w bc jk (ap_unique w xb xj) (ap_unique w yc yk)
  exact (an_group w).cancel (an_swap w ((ag_rows w am_refl q p).mp s)) (an_swap w t) am_refl

theorem wa_aligned (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x y a) : Aligned Q e a := by
  obtain ⟨_,_,_,_,_,_,_,_,yc,yd,ad,bc,s⟩ := h
  exact az_diff_axis w (am_closed w bc yc.1) (am_closed w ad yd.1) (an_swap w s)

theorem wa_compat (w : rw_marked Q e o f M D P) (h : wa Q e f o x y z)
    (rx : SameRow Q x u) (ry : SameRow Q y v) (rz : SameRow Q z t) :
    wa Q e f o u v t := by
  obtain ⟨a,b,c,d,p,q,xa,xb,yc,yd,ad,bc,s⟩ := h
  exact ⟨a,b,c,d,p,q,ap_compat w xa rx am_refl am_refl,ap_compat w xb rx am_refl am_refl,
    ap_compat w yc ry am_refl am_refl,ap_compat w yd ry am_refl am_refl,
    ad,bc,(ag_rows w rz am_refl am_refl).mp s⟩

theorem wa_first (w : rw_marked Q e o f M D P) (h : ap_value Q e o x e a) :
    wa Q e f o x f a := by
  have g := an_group w
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨fe,ff⟩ := ap_coordinates w (g.reversible.zero g.origin f).1 am_one_left (am_null w)
  exact ⟨a,b,o,e,a,o,h,xb,fe,ff,am_one_right w h.1,am_zero_right w xb.1,
    (g.reversible.zero g.origin a).2⟩

theorem wa_second (w : rw_marked Q e o f M D P) (h : ap_value Q e o x f b) :
    wa Q e f o e x b := by
  have g := an_group w
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨ee,ef⟩ := ap_coordinates w (g.reversible.zero g.origin e).2
    (am_zero_left (x := f)) am_unit
  exact ⟨e,o,a,b,b,o,ee,ef,xa,h,am_one_left,am_zero_left,(g.reversible.zero g.origin b).2⟩

theorem wa_read (w : rw_marked Q e o f M D P)
    (h : wa Q e f o x f a) : ap_value Q e o x e a := by
  obtain ⟨b,xb,_⟩ := ap_total w x e
  exact ap_compat w xb am_refl am_refl (wa_unique w (wa_first w xb) h)

theorem wa_other (w : rw_marked Q e o f M D P)
    (h : wa Q e f o e x b) : ap_value Q e o x f b := by
  obtain ⟨a,xa,_⟩ := ap_total w x f
  exact ap_compat w xa am_refl am_refl (wa_unique w (wa_second w xa) h)

theorem wa_unit (w : rw_marked Q e o f M D P) : wa Q e f o e f e :=
  wa_first w (ap_scalar w am_unit)

theorem wa_self (w : rw_marked Q e o f M D P) (x : X) : wa Q e f o x x o := by
  have g := an_group w
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨b,xb,_⟩ := ap_total w x f
  obtain ⟨p,ab,_⟩ := am_total w xa.1 b
  exact ⟨a,b,a,b,p,p,xa,xb,xa,xb,ab,ah_reverse w xb.1 ab,(g.reversible.zero g.origin p).1⟩

theorem wa_flip (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (n : IntrinsicSum Q a b o) : wa Q e f o y x b := by
  obtain ⟨i,j,k,l,p,q,xi,xj,yk,yl,il,jk,s⟩ := h
  have g := an_group w
  exact ⟨k,l,i,j,q,p,yk,yl,xi,xj,ah_reverse w yk.1 jk,ah_reverse w yl.1 il,
    az_rotate w (an_swap w n) s (g.reversible.zero g.origin q).1⟩

theorem wa_scale (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (p : am_mul Q e o b x u) (q : am_mul Q e o b a c) : wa Q e f o u y c := by
  obtain ⟨i,j,k,l,m,n,xi,xj,yk,yl,il,jk,s⟩ := h
  have rb := ad_axis w p
  obtain ⟨i',bi,_⟩ := am_total w rb i
  obtain ⟨j',bj,_⟩ := am_total w rb j
  obtain ⟨m',bm,_⟩ := am_total w rb m
  obtain ⟨n',bn,_⟩ := am_total w rb n
  exact ⟨i',j',k,l,m',n',ap_linear w xi p bi,ap_linear w xj p bj,yk,yl,
    am_compose w bi il bm,am_compose w bj jk bn,ag_distrib w s q bn bm⟩

/-- Add the two defining determinant equations and reorder summands. -/
theorem wa_collect (w : rw_marked Q e o f M D P)
    (am : IntrinsicSum Q a m i) (bn : IntrinsicSum Q b t j)
    (ab : IntrinsicSum Q a b c) (mn : IntrinsicSum Q m t d)
    (ij : IntrinsicSum Q i j z) : IntrinsicSum Q c d z := by
  have g := an_group w
  obtain ⟨k,mj⟩ := g.reversible.total m j
  have ak := az_rotate w am mj ij
  have bk := az_rotate w bn (an_swap w mn) (an_swap w mj)
  obtain ⟨l,cd⟩ := g.reversible.total c d
  exact (ag_rows w am_refl am_refl (g.assoc ab bk cd ak)).mp cd

theorem wa_add (w : rw_marked Q e o f M D P) (h : wa Q e f o x k a)
    (g : wa Q e f o y k b) (s : IntrinsicSum Q x y u) (t : IntrinsicSum Q a b c) :
    wa Q e f o u k c := by
  obtain ⟨i,j,v,r,p,q,xi,xj,kv,kr,ir,jv,aq⟩ := h
  obtain ⟨l,m,_,_,d,n,yl,ym,kv',kr',lr',mv',bn⟩ := g
  have lr := am_move w lr' am_refl (ap_unique w kr' kr) am_refl
  have mv := am_move w mv' am_refl (ap_unique w kv' kv) am_refl
  have group := an_group w
  obtain ⟨i',il⟩ := group.reversible.total i l
  obtain ⟨j',jm⟩ := group.reversible.total j m
  have ui := ap_add w xi yl s il
  have uj := ap_add w xj ym s jm
  obtain ⟨p',p'r,_⟩ := am_total w ui.1 r
  obtain ⟨q',q'v,_⟩ := am_total w uj.1 v
  exact ⟨i',j',v,r,p',q',ui,uj,kv,kr,p'r,q'v,
    wa_collect w aq bn t (ad_right w group jm jv mv q'v) (ad_right w group il ir lr p'r)⟩

#print axioms wa
#print axioms wa_total
#print axioms wa_unique
#print axioms wa_aligned
#print axioms wa_compat
#print axioms wa_first
#print axioms wa_second
#print axioms wa_read
#print axioms wa_other
#print axioms wa_unit
#print axioms wa_self
#print axioms wa_flip
#print axioms wa_scale
#print axioms wa_collect
#print axioms wa_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
