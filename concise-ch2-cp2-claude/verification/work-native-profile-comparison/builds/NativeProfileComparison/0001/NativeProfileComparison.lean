import NativeProfileRealize
import NativeProfileBridgeTerms

/-! Converse comparison. Even a relation between carriers with many
representatives must induce the same comparison of rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

variable {G : X → Y → Prop}

theorem Compares.polar (g : Compares Q e f i R a b c G)
    (h : Three Q e f i) (k : Three R a b c)
    (d : Axial Q e R a G x p) (test : PolarWindow Q e f i x t s) :
    PolarWindow R a b c p t s := by
  obtain ⟨z,rz,hit,w⟩ := test
  obtain ⟨q,l⟩ := g.1.ray g.2.1 rz
  exact ⟨q,l.2.2,(g.1.edge d.1 l.1).mp hit,
    g.1.window h k g.2.1 g.2.2.1 g.2.2.2 l t s w⟩

theorem Compares.tests (g : Compares Q e f i R a b c G)
    (h : Three Q e f i) (k : Three R a b c)
    (d : Axial Q e R a G x p) : SameTests Q e f i x R a b c p :=
  ⟨g.1.origin d.1,fun t s =>
    ⟨g.1.window h k g.2.1 g.2.2.1 g.2.2.2 d t s,
     g.1.flip.window k h g.2.1 g.2.2.1 g.2.2.2 d.flip t s⟩,
    fun _ _ => ⟨g.polar h k d,g.flip.polar k h d.flip⟩⟩

theorem Compares.covers (g : Compares Q e f i R a b c G)
    (h : Three Q e f i) (k : Three R a b c) : Covers Q e f i R a b c := by
  intro x y z step
  obtain ⟨rx,ry,rz⟩ := step_axes step
  obtain ⟨u,mul,add⟩ := step
  obtain ⟨_,gx⟩ := g.1.ray g.2.1 rx
  obtain ⟨_,gy⟩ := g.1.ray g.2.1 ry
  obtain ⟨_,gz⟩ := g.1.ray g.2.1 rz
  obtain ⟨_,gu⟩ := g.1.ray g.2.1 (PencilMoves.product_axis mul)
  exact ⟨_,_,_,⟨_,g.1.times g.2.1 g.2.2.1 gx gy gu mul,
    g.1.plus g.2.1 g.2.2.1 gu gx gz add⟩,g.tests h k gx,g.tests h k gy,g.tests h k gz⟩

theorem Compares.matches (g : Compares Q e f i R a b c G)
    (h : Three Q e f i) (k : Three R a b c) (d : G x p) : Matches Q e f i x R a b c p := by
  obtain ⟨u,v,gx⟩ := h.ground.2.moves.grid.cover x
  obtain ⟨_,gu⟩ := g.1.ray g.2.1 gx.1
  obtain ⟨_,gv⟩ := g.1.ray g.2.1 gx.2.1
  exact ⟨_,_,_,_,gx,g.1.grid g.2.1 g.2.2.1 gu gv d gx,g.tests h k gu,g.tests h k gv⟩

theorem comparison_iff (h : Three Q e f i) (k : Three R a b c) :
    (∃ G, Compares Q e f i R a b c G) ↔ SameTable Q e f i R a b c :=
  ⟨fun ⟨_,g⟩ => ⟨g.covers h k,g.flip.covers k h⟩,fun table => ⟨_,table.compare h k⟩⟩

/-- Every correspondence agrees with the canonical one up to change
of representative. The argument holds without stable equality. -/
theorem Compares.exact (g : Compares Q e f i R a b c G)
    (h : Three Q e f i) (k : Three R a b c) (x : X) (p : Y) :
    Matches Q e f i x R a b c p ↔ ∃ q, G x q ∧ SameRow R q p := by
  constructor
  · intro m
    obtain ⟨q,link⟩ := g.1.left x
    exact ⟨q,link,(g.matches h k link).unique h k m⟩
  · rintro ⟨q,link,same⟩
    exact (g.matches h k link).trans k ((matches_iff_row k).mpr same)

theorem Compares.agree {H : X → Y → Prop} (g : Compares Q e f i R a b c G)
    (d : Compares Q e f i R a b c H) (h : Three Q e f i) (k : Three R a b c)
    (gx : G x p) (dx : H x q) : SameRow R p q :=
  (g.matches h k gx).unique h k (d.matches h k dx)

/-- On canonical row names no stability or representative choices are needed. -/
theorem rows_unique {H : X → Y → Prop} (g : Compares Q e f i R a b c G)
    (d : Compares Q e f i R a b c H) (h : Three Q e f i) (k : Three R a b c)
    (gx : G x p) (dy : H y q) {A : RowPoint R a} {B : RowPoint R a}
    (ep : RowPoint.Rep b A p) (eq : RowPoint.Rep b B q) :
    SameRow Q x y ↔ A=B := by
  apply Iff.trans _ (k.row_equal ep eq)
  constructor
  · intro same
    have m := ((matches_iff_row h).mpr same).trans h (d.matches h k dy)
    exact (g.matches h k gx).unique h k m
  · intro same
    have m := ((matches_iff_row k).mpr same).trans k (d.flip.matches k h dy)
    exact (g.flip.matches k h gx).unique k h m

#print axioms Compares.covers
#print axioms comparison_iff
#print axioms Compares.exact
#print axioms Compares.agree
#print axioms rows_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile
