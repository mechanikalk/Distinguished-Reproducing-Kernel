import NativeTransposePartial

/-! On an occupied table the partial return tests force the exact compact model. All observed labels of a partial table persist in the completion. -/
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

def EveryCell (K : X → X → X → Prop) := ∀ x y, ∃ z, K x y z

def TransposeTest (K : X → X → X → Prop) (e f o : X) :=
  WholeTest K e f o ∧ EveryCell K

def StripComplete (K : X → X → X → Prop) (e f o : X) :=
  StripTest K e f o ∧ EveryCell K

def HasTranspose (K : X → X → X → Prop) := ∃ e f o, TransposeTest K e f o

theorem crosses_twin (p : Spine Q e f o) (c : Abelian Q e f) (b : Bool) :
    Crosses (Dual Q e b) (Twin Q e f) := by
  refine ⟨twin_total p,?_,fun r s => twin_dual_flip p c r s b⟩
  intro x
  obtain ⟨_,v⟩ := twin_total p x
  exact ⟨_,v.reverse p⟩

theorem ReturnsCells.exact (h : ReturnsCells K e f o) (all : EveryCell K) :
    Agree K (Dual (KernelEdges K) e true) := by
  intro x y z
  obtain ⟨_,r⟩ := all x y
  exact ⟨h.sound _ _ _,fun v => compact_single h.spine (h.sound _ _ _ r) v ▸ r⟩

theorem StripComplete.rebuild (s : StripComplete K e f o) :
    Reconstructs (KernelEdges K) e f o K :=
  direct_dual.mpr ⟨s.1.start,s.1.1.exact s.2⟩

theorem return_of_model (s : Start (KernelEdges K) e f o)
    (h : Agree K (Dual (KernelEdges K) e true)) : TransposeTest K e f o := by
  have p := s.1.spine
  have m := (motion_converse p).toMotionCore
  have total : EveryCell K := by
    intro x y
    obtain ⟨_,_,v,_⟩ := compact_value p x y
    exact ⟨_,(h _ _ _).mpr v⟩
  have constant (y : X) := (h _ _ _).mpr (compact_at_origin p y).1
  obtain ⟨a,_,_,k⟩ := origin_reading p
  refine ⟨⟨⟨?_,⟨a,e,(h _ _ _).mpr k⟩,⟨o,p.origin e⟩,m.reverse,m.exchange,m.orbits,
    distinguished_spine p,fun x => total x e,
    fun _ _ _ v => (movement_cell p _ _ _).mpr ((h _ _ _).mp v)⟩,?_⟩,total⟩
  · have val {x z : X} (v : K o x z) : z=e :=
      compact_single p ((h _ _ _).mp v) (compact_at_origin p _).1
    exact fun x y z => ⟨fun v => (val v).symm ▸ constant y,fun v => (val v).symm ▸ constant x⟩
  exact ⟨_,(crosses_agree h).mpr (crosses_twin p ((commute_abelian p).mp s.2.1) true)⟩

theorem transpose_iff : TransposeTest K e f o ↔ StripComplete K e f o :=
  ⟨fun t => ⟨t.1.strip,t.2⟩,fun s =>
    return_of_model s.1.start (s.1.1.exact s.2)⟩

theorem transpose_model : TransposeTest K e f o ↔ Reconstructs (KernelEdges K) e f o K :=
  ⟨fun t => (transpose_iff.mp t).rebuild,fun r =>
    return_of_model (direct_dual.mp r).1 (direct_dual.mp r).2⟩

theorem transpose_datum : TransposeTest K e f o ↔ Datum K e f o :=
  transpose_model.trans self_consistent

theorem transpose_state : TransposeTest K e f o ↔ MotionState (KernelEdges K) e f o K :=
  transpose_datum.trans (table_datum.symm.trans motion_table)

#print axioms EveryCell
#print axioms TransposeTest
#print axioms StripComplete
#print axioms HasTranspose
#print axioms crosses_twin
#print axioms ReturnsCells.exact
#print axioms StripComplete.rebuild
#print axioms return_of_model
#print axioms transpose_iff
#print axioms transpose_model
#print axioms transpose_datum
#print axioms transpose_state
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
