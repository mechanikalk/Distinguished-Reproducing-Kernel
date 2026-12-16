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

theorem rd_count (h : rd_possible Q e o a) : rc_count Q e o a := by
  obtain ⟨_,p⟩ := h
  exact p (fun _ x => rc_count Q e o x) (fun _ r => rc_null r)
    (fun _ _ _ _ hx _ s => rc_succ hx s)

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

theorem rd_equiv (w : rw_marked Q e o f M D P) :
    rd_terminal Q e o a ↔ rd_height Q e o a := by
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  exact (rd_terminal_iff w ee be).trans (rd_height_iff w ee be).symm

theorem rd_transfer (d : Equivalent Q N) (p : rd_possible Q e o a) : rd_possible N e o a := by
  obtain ⟨I,h⟩ := p
  refine ⟨I,h (rd_depth N e o) (fun x r => rd_seed ((d.row _ _).mp r)) ?_⟩
  rintro U V x y dep ⟨r,v,hv,miss,keep⟩ s
  refine rd_step dep ⟨r,v,hv,fun rv => miss ((d _ _).mpr rv),?_⟩ ((d.sum _ _ _).mp s)
  intro t
  exact (keep t).trans ⟨fun k => ⟨k.1,(d _ _).mp k.2⟩,fun k => ⟨k.1,(d _ _).mpr k.2⟩⟩

/-- Agreement of contact tables suffices to transfer the stopping
    criterion, without any names for powers, fields or orders. -/
theorem rd_readback (d : Equivalent Q N) :
    rd_terminal Q e o a ↔ rd_terminal N e o a :=
  ⟨fun h => ⟨rd_transfer d h.1,fun x s p =>
      h.2 x ((d.sum _ _ _).mpr s) (rd_transfer d.reverse p)⟩,
    fun h => ⟨rd_transfer d.reverse h.1,fun x s p =>
      h.2 x ((d.sum _ _ _).mp s) (rd_transfer d p)⟩⟩

theorem rd_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P b c, rw_marked Q e o f M D P ∧
      IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      rc_count Q e o c ∧ ¬ SameRow Q c o ∧ rd_height Q e o c ∧
      (∀ a, rd_terminal Q e o a ↔ rd_height Q e o a) ∧
      (∀ a, rd_height Q e o a ↔ SameRow Q a c) ∧
      (∀ a, rd_possible Q e o a ↔ SameRow Q a o ∨ SameRow Q a e ∨
        SameRow Q a b ∨ SameRow Q a c) ∧
      ∀ (I J K L S : X → Prop), rd_cut Q I J → rd_cut Q J K →
        rd_cut Q K L → ¬ rd_cut Q L S := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have two := rc_succ (rc_one w) ee
  exact ⟨e,o,f,M,D,P,b,c,w,ee,be,rc_succ two be,roc_live w two be,
    (rd_height_iff w ee be).mpr am_refl,
    fun _ => rd_equiv w,fun _ => rd_height_iff w ee be,fun _ => rd_range w ee be,
    fun _ _ _ _ _ => rd_no_four w⟩

#print axioms rd_cut
#print axioms rd_depth
#print axioms rd_possible
#print axioms rd_height
#print axioms rd_terminal
#print axioms rd_seed
#print axioms rd_step
#print axioms rd_count
#print axioms rd_common
#print axioms rd_no_four
#print axioms rd_three
#print axioms rd_move
#print axioms rd_bound
#print axioms rd_range
#print axioms rd_max
#print axioms rd_height_iff
#print axioms rd_terminal_iff
#print axioms rd_equiv
#print axioms rd_transfer
#print axioms rd_readback
#print axioms rd_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
