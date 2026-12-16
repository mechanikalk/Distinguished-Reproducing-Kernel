import ReturnMeetStillDir

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The two positive readings and their joint absence exhaust the
answers on this direction, including all aliases of its two labels. -/
theorem mt_colours (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) :
    Same Q a x y ↔ (Q x a ↔ Q y a) ∧ (Q x b ↔ Q y b) ∧
      (sx_quiet Q a x ↔ sx_quiet Q a y) := by
  have ab : Radial Q a b := .inr d.2.2.2.2.1
  constructor
  · intro s
    exact ⟨s a (.inl rfl),s b ab,fun h t rt yt => h _ rt ((s _ rt).mpr yt),
      fun h t rt xt => h _ rt ((s _ rt).mp xt)⟩
  intro h t rt
  have useRow {p q u : X} (r : SameRow Q p q) : Q u p ↔ Q u q :=
    ⟨fun up => sym _ _ ((r u).mp (sym _ _ up)),fun uq => sym _ _ ((r u).mpr (sym _ _ uq))⟩
  rcases d.2.2.2.2.2.1 t rt with r|r
  · exact (useRow r).trans (h.1.trans (useRow r).symm)
  exact (useRow r).trans (h.2.1.trans (useRow r).symm)

theorem mt_equal (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) :
    (Q x a ∧ Q y a) ∨ (Q x b ∧ Q y b) ∨
      (sx_quiet Q a x ∧ sx_quiet Q a y) → Same Q a x y := by
  rintro (⟨xa,ya⟩|⟨xb,yb⟩|⟨qx,qy⟩)
  · exact rb_shift_meet sym xa ya
  · have stop {z} (zb : Q z b) (za : Q z a) :=
      d.2.2.2.2.1 ⟨z,sym _ _ za,sym _ _ zb⟩
    have no {z} (zb : Q z b) (q : sx_quiet Q a z) := q b (.inr d.2.2.2.2.1) zb
    exact (mt_colours sym d).mpr ⟨⟨fun h => (stop xb h).elim,fun h => (stop yb h).elim⟩,
      ⟨fun _ => yb,fun _ => xb⟩,fun h => (no xb h).elim,fun h => (no yb h).elim⟩
  exact fun t rt => ⟨fun h => (qx t rt h).elim,fun h => (qy t rt h).elim⟩

theorem mt_shift_neq (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (h : (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧ (sx_quiet Q a x ↔ Q y a)) :
    ¬ Same Q a x y := by
  intro eq
  obtain ⟨u,v,w⟩ := (mt_colours sym d).mp eq
  rcases d.2.2.2.2.2.2 x with xa|xb|qx
  · exact d.2.2.2.2.1 ⟨y,sym _ _ (u.mp xa),sym _ _ (h.1.mp xa)⟩
  · exact h.2.1.mp xb b (.inr d.2.2.2.2.1) (v.mp xb)
  exact w.mp qx a (.inl rfl) (h.2.2.mp qx)

theorem mt_split (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M) :
    (∀ x y, M x y → Same Q a x y) ∨ (∀ x y, M x y → ¬ Same Q a x y) := by
  rcases r.2 a b d with h|h|h
  · exact .inl h
  · exact .inr fun _ _ xy => mt_shift_neq sym d (h _ _ xy)
  right
  intro x y xy eq
  obtain ⟨u,v,w⟩ := h _ _ xy
  exact mt_shift_neq sym d (x:=y) (y:=x) ⟨v.symm,w.symm,u.symm⟩ (fun t rt => (eq t rt).symm)

#print axioms mt_colours
#print axioms mt_equal
#print axioms mt_shift_neq
#print axioms mt_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
