import ReturnArithmeticProduct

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

theorem az_phase (w : rw_marked Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,am_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem az_cross (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := rw_cyclic w A B h
  exact (rw_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem az_outer (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := az_cross w h xy ty ti cx cd dz
  exact am_trans (az_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem az_middle (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := az_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := az_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem az_square (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := az_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (az_outer w h yc dc dt xy xb bv)


/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem az_root (w : rw_marked Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,_,_,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (rw_excluded w h ea)
  have q := am_exact w p
  have r := rw_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem az_central (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨A,B,q,r⟩ := az_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (az_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem az_normal (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := az_cross w h xa ua ui bx bj jk
  have lk := az_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))


/-- At the reference point, centrality includes the exceptional row. -/
theorem az_centre (w : rw_marked Q e o f M D P) (ei : P e i)
    (ia : am_mul Q e o i a u) (ai : am_mul Q e o a i v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  rcases ai with ⟨ao,vo⟩|⟨H,J,h,ea,iv⟩
  · exact am_trans ((am_zero w ia).mpr (.inr ao)) (am_rev vo)
  obtain ⟨b,ab⟩ := p.1.1 a
  have ub := am_congr w ia (am_of p ei ab) am_refl am_refl
  exact am_trans ub (az_central w (am_exact w h) ea ab ei iv)

theorem az_normal_mul (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (ea : H e a) (be : J b e) (ab : am_mul Q e o a b u) (ba : am_mul Q e o b a v) :
    SameRow Q u v := by
  obtain ⟨i,bi⟩ := h.1.1 b
  obtain ⟨j,ja⟩ := h.2.1.2.1 a
  have ui := am_congr w ab (am_of h ea bi) am_refl am_refl
  have jv := am_congr w (am_of (rb_shift_back (sc_swap w.1 h)) be ja) ba am_refl am_refl
  exact am_trans ui (am_trans (am_rev (az_normal w h ea ja be bi)) jv)



/-- Centrality passes to the reversed partner by reading the two
    composites backwards through their partners. -/
theorem az_other (w : rw_marked Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := az_central w s ez zr ei ik
  have c := (rw_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)

theorem az_other_centre (w : rw_marked Q e o f M D P) (t : sc_pair Q P T) (je : T j e)
    (ja : am_mul Q e o j a u) (aj : am_mul Q e o a j v) : SameRow Q u v := by
  rcases aj with ⟨ao,vo⟩|⟨H,J,h,ea,jv⟩
  · exact am_trans ((am_zero w ja).mpr (.inr ao)) (am_rev vo)
  obtain ⟨b,ba⟩ := t.2.1.2.1 a
  have ub := am_congr w ja (am_of (rb_shift_back (sc_swap w.1 t)) je ba) am_refl am_refl
  exact am_trans ub (az_other w t (am_exact w h) ea ba je jv)

/-- A single distinguishing phase separates the two products at every
    nonzero scalar. The dichotomy on the axis comes from the grid. -/
theorem az_separate (w : rw_marked Q e o f M D P) (t : sc_pair Q P T)
    (ei : P e i) (je : T j e) (ne : ¬ SameRow Q i j) (ax : Aligned Q e a)
    (ia : am_mul Q e o i a u) (ja : am_mul Q e o j a v) :
    SameRow Q u v ↔ SameRow Q a o := by
  constructor
  · intro r
    rcases ra_axis w ax with ao|⟨H,J,h,ea⟩
    · exact ao
    obtain ⟨b,ib⟩ := h.1.1 i
    obtain ⟨c,jc⟩ := h.1.1 j
    have ub := az_centre w ei ia (am_of h ea ib)
    have vc := az_other_centre w t je ja (am_of h ea jc)
    exact (ne ((ge_rows h ib jc).mpr (am_trans (am_rev ub) (am_trans r vc)))).elim
  intro ao
  exact am_trans ((am_zero w ia).mpr (.inr ao)) (am_rev ((am_zero w ja).mpr (.inr ao)))

#print axioms az_phase
#print axioms az_cross
#print axioms az_outer
#print axioms az_middle
#print axioms az_square
#print axioms az_root
#print axioms az_central
#print axioms az_normal
#print axioms az_centre
#print axioms az_normal_mul
#print axioms az_other
#print axioms az_other_centre
#print axioms az_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
