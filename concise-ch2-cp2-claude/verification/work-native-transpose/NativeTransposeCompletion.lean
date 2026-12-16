import NativeTransposeExact

/-! An occupied pivot column pins the unit and origin. Complete the partial table over its own incidence and characterize maximality by full recovery. -/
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

def Finishes (K L : X → X → X → Prop) :=
  Subtable K L ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧ HasTranspose L

def MaxStrip (K : X → X → X → Prop) :=
  (∃ e f o, StripTest K e f o) ∧
    ∀ L, (∃ a i j, ReturnsCells L a i j) → Subtable K L → Subtable L K

theorem StripTest.restore (h : StripTest K e f o) :
    Reconstructs (KernelEdges K) e f o (MovementCell (KernelEdges K) e f o) :=
  direct_dual.mpr ⟨h.start,movement_cell h.1.spine⟩

theorem StripTest.finish (h : StripTest K e f o) :
    Finishes K (MovementCell (KernelEdges K) e f o) :=
  ⟨h.1.returns,h.restore.both.1,e,f,o,transpose_model.mpr (h.restore.under h.restore.both.1)⟩

theorem ReturnsCells.pins (h : ReturnsCells K e f o) (l : ReturnsCells L a i j)
    (sub : Subtable K L) : o=j ∧ e=a :=
  (l.row _ _).mp (fun y => sub _ _ _ ((h.row o e).mpr ⟨rfl,rfl⟩ y))

theorem StripTest.unique (h : StripTest K e f o) (v : Finishes K L) :
    Agree (MovementCell (KernelEdges K) e f o) L := by
  obtain ⟨sub,g,a,i,j,t⟩ := v
  obtain ⟨rfl,rfl⟩ := h.1.pins t.1.1 sub
  exact (h.restore.unique ((transpose_model.mp t).under (fun x y => (g x y).symm))).2.1

theorem strip_maximal : MaxStrip K ↔ HasTranspose K := by
  constructor
  · rintro ⟨⟨e,f,o,h⟩,max⟩
    obtain ⟨s,_,a,i,j,t⟩ := h.finish
    have back := max _ ⟨a,i,j,t.1.1⟩ s
    refine ⟨e,f,o,transpose_iff.mpr ⟨h,fun x y => ?_⟩⟩
    obtain ⟨z,v⟩ := t.2 x y
    exact ⟨z,back _ _ _ v⟩
  rintro ⟨e,f,o,t⟩
  refine ⟨⟨e,f,o,t.1.strip⟩,?_⟩
  rintro L ⟨_,_,_,h⟩ sub x y z k
  obtain ⟨_,v⟩ := t.2 x y
  exact h.determined (sub _ _ _ v) k ▸ v

#print axioms Finishes
#print axioms MaxStrip
#print axioms StripTest.restore
#print axioms StripTest.finish
#print axioms ReturnsCells.pins
#print axioms StripTest.unique
#print axioms strip_maximal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
