import NativeTransposeProject
import NativeTransposeRows

/-! Observed cells are generated from their own table. The pivot column is occupied. -/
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

def CoversColumn (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ z, K x e z

structure ReturnsCells (K : X → X → X → Prop) (e f o : X) : Prop where
  flat : FlatValues K o
  used : ∃ x y, K x y o
  missing : ∃ x, ¬ KernelEdges K x e
  reverse : ∀ {a x}, ImagePoint (KernelEdges K) e o a → KernelEdges K a x → KernelEdges K x a
  exchange : ExchangeAxes (KernelEdges K) e f
  rotation : Rotation (KernelEdges K) e o
  separates : Distinguished (KernelEdges K) e f o
  column : CoversColumn K e
  returns : Subtable K (MovementCell (KernelEdges K) e f o)

variable (h : ReturnsCells K e f o)
include h

theorem ReturnsCells.openColumn : OpenColumn (KernelEdges K) e f o := by
  intro x
  obtain ⟨z,k⟩ := h.column x
  exact ⟨z,h.returns _ _ _ k⟩

theorem ReturnsCells.origin : Origin (KernelEdges K) o := by
  intro u m
  have all (x : X) := flat_uniform h.flat u x m
  have common (x : X) := h.reverse (.inl rfl) (all x)
  have see (x : X) : KernelEdges K e e ↔ KernelEdges K x e := by
    obtain ⟨_,_,_,_,_,r,_⟩ := h.openColumn x
    have eq := r.1.resolve_right (fun n => n ⟨o,common e,common _⟩)
    exact eq.symm ▸ r.2 Eq e e (unchanged _) rfl rfl rfl
  obtain ⟨x,n⟩ := h.missing
  exact n ((see x).mp ((see o).mpr (all e)))

theorem ReturnsCells.core : MotionCore (KernelEdges K) e f o :=
  column_core h.origin h.separates h.reverse h.exchange h.rotation h.openColumn

theorem ReturnsCells.constant : ∃ z, ConstantRow K o z := by
  obtain ⟨z,w⟩ := h.column o
  exact ⟨z,fun y => (h.flat e y z).mp w⟩

theorem ReturnsCells.spine : Spine (KernelEdges K) e f o := by
  obtain ⟨x,y,k⟩ := h.used
  obtain ⟨_,w⟩ := h.constant
  exact column_spine h.origin h.separates h.reverse h.exchange h.rotation h.openColumn
    (h.returns _ _ _ k) ⟨_,_,k,w⟩

theorem ReturnsCells.sound : Subtable K (Dual (KernelEdges K) e true) :=
  fun _ _ _ k => (movement_cell h.spine _ _ _).mp (h.returns _ _ _ k)

theorem ReturnsCells.determined (s : K x y z) (t : K x y w) : z=w :=
  compact_single h.spine (h.sound _ _ _ s) (h.sound _ _ _ t)

theorem ReturnsCells.pivot (x z : X) : K x e z ↔ Dual (KernelEdges K) e true x e z := by
  obtain ⟨_,k⟩ := h.column x
  exact ⟨h.sound _ _ _,fun t => compact_single h.spine (h.sound _ _ _ k) t ▸ k⟩

#print axioms CoversColumn
#print axioms ReturnsCells
#print axioms ReturnsCells.openColumn
#print axioms ReturnsCells.origin
#print axioms ReturnsCells.core
#print axioms ReturnsCells.constant
#print axioms ReturnsCells.spine
#print axioms ReturnsCells.sound
#print axioms ReturnsCells.determined
#print axioms ReturnsCells.pivot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
