import NativeTransposeMotions

/-! A used label absent from its own row and column. Neither an incidence input nor a direction for its contacts is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def MarkedCells (K : X → X → X → Prop) (e f o : X) :=
  (∃ x y, K x y o) ∧ (∀ x, ¬ Touches K o o x) ∧ DistinctRows K ∧ CellMotions K e f o ∧
    Distinguished (Touches K o) e f o ∧ CoversColumn K e ∧
    Subtable K (MovementCell (Touches K o) e f o)

def SymmetryTest (K : X → X → X → Prop) (e f o : X) :=
  MarkedCells K e f o ∧ EveryCell K

theorem Touches.swap (t : Touches K o x y) : Touches K o y x :=
  Or.symm t

theorem Crosses.touches (d : Crosses K D) (o : X) :
    Bridge (Touches K o) (Touches K o) D :=
  ⟨d.1,d.2.1,fun dx dy => or_congr (d.2.2 dx dy o) (d.2.2 dy dx o) |>.trans or_comm⟩

variable (h : MarkedCells K e f o)
include h

theorem MarkedCells.spine : Spine (Touches K o) e f o := by
  obtain ⟨⟨x,y,v⟩,ho,r,m,s,c,b⟩ := h
  obtain ⟨_,a,t⟩ := m.moves r
  refine column_spine ho s (fun _ => Touches.swap) a t ?_ (b _ _ _ v) (.inl v)
  intro x
  obtain ⟨_,k⟩ := c x
  exact ⟨_,b _ _ _ k⟩

theorem MarkedCells.sound : Subtable K (Dual (Touches K o) e true) :=
  fun _ _ _ v => (movement_cell h.spine _ _ _).mp (h.2.2.2.2.2.2 _ _ _ v)

theorem MarkedCells.pivot (x z : X) : K x e z ↔ Dual (Touches K o) e true x e z := by
  obtain ⟨_,k⟩ := h.2.2.2.2.2.1 x
  exact ⟨h.sound _ _ _,fun t => compact_single h.spine (h.sound _ _ _ k) t ▸ k⟩

theorem MarkedCells.anchor : Anchor (Touches K o) e := by
  obtain ⟨_,r,s,k⟩ := origin_reading h.spine
  exact ⟨_,_,h.spine.origin,r,s,.inl ((h.pivot _ _).mpr k)⟩

theorem MarkedCells.start : Start (Touches K o) e f o := by
  obtain ⟨D,d⟩ := (h.2.2.2.1.moves h.2.2.1).1
  obtain ⟨g,de⟩ := d.1 e
  refine shared_start h.spine h.anchor (d.touches o) de ?_
  intro x u _ dx
  obtain ⟨_,k⟩ := h.2.2.2.2.2.1 x
  exact reverse_shared h.spine (h.sound _ _ _ k) (h.sound _ _ _ ((d.2.2 dx de _).mp k))

theorem MarkedCells.restore :
    Reconstructs (Touches K o) e f o (MovementCell (Touches K o) e f o) :=
  direct_dual.mpr ⟨h.start,movement_cell h.spine⟩

omit h in
theorem SymmetryTest.model (w : SymmetryTest K e f o) :
    Reconstructs (Touches K o) e f o K := by
  refine direct_dual.mpr ⟨w.1.start,fun x y z => ?_⟩
  obtain ⟨_,l⟩ := w.2 x y
  exact ⟨w.1.sound _ _ _,fun t => compact_single w.1.spine (w.1.sound _ _ _ l) t ▸ l⟩

omit h in
theorem symmetry_test : SymmetryTest K e f o ↔ TransposeTest K e f o := by
  refine ⟨fun w => transpose_model.mpr (w.model.under w.model.both.1),fun t => ?_⟩
  obtain ⟨s,v⟩ := direct_dual.mp ((transpose_model.mp t).under t.contacts)
  have p := s.1.spine
  exact ⟨⟨t.1.1.used,p.origin,t.separates,t.moves,distinguished_spine p,fun x => t.2 x e,
    fun _ _ _ k => (movement_cell p _ _ _).mpr ((v _ _ _).mp k)⟩,t.2⟩

omit h in
theorem symmetry_datum : SymmetryTest K e f o ↔ Datum K e f o :=
  symmetry_test.trans transpose_datum

omit h in
theorem SymmetryTest.direction (w : SymmetryTest K e f o) (x y : X) :
    Touches K o x y ↔ K x y o :=
  (w.model.both.1 x y).trans ((symmetry_test.mp w).1.1.edge x y)

#print axioms MarkedCells
#print axioms SymmetryTest
#print axioms Touches.swap
#print axioms Crosses.touches
#print axioms MarkedCells.spine
#print axioms MarkedCells.sound
#print axioms MarkedCells.pivot
#print axioms MarkedCells.anchor
#print axioms MarkedCells.start
#print axioms MarkedCells.restore
#print axioms SymmetryTest.model
#print axioms symmetry_test
#print axioms symmetry_datum
#print axioms SymmetryTest.direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
