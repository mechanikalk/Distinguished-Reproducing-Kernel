import NativeTransposeAnchor
import NativeTransposeExtend
import NativeTransposeAdjoint

/-! A correspondence reversing the observed labels acts on every missing cell of the completed table. On the original partial table only the pivot column is needed once incidence is matched. -/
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

def MatchesStrip (K : X → X → X → Prop) (e : X) (D : X → X → Prop) :=
  Bridge (KernelEdges K) (KernelEdges K) D ∧ ∃ g, D e g ∧
    ∀ x u, Radial (KernelEdges K) e x → D x u → ∃ z, K x e z ∧ K g u z

def StripTest (K : X → X → X → Prop) (e f o : X) :=
  ReturnsCells K e f o ∧ ∃ D, MatchesStrip K e D

def WholeTest (K : X → X → X → Prop) (e f o : X) :=
  ReturnsCells K e f o ∧ Exchangeable K

variable (h : ReturnsCells K e f o)
include h

theorem ReturnsCells.matches (k : Crosses K D) : MatchesStrip K e D := by
  have d := h.core
  refine ⟨⟨k.1,k.2.1,?_⟩,?_⟩
  · intro x y u v a b
    exact (h.edge x y).trans ((k.2.2 a b o).trans (((h.edge v u).symm).trans
      ⟨d.symm _ _,d.symm _ _⟩))
  obtain ⟨g,de⟩ := k.1 e
  refine ⟨g,de,fun x u _ dx => ?_⟩
  obtain ⟨_,v⟩ := h.column x
  exact ⟨_,v,(k.2.2 dx de _).mp v⟩

theorem ReturnsCells.shared (k : MatchesStrip K e D) :
    ∃ g, D e g ∧ SharesRow (Dual (KernelEdges K) e true) (KernelEdges K) D e g := by
  obtain ⟨g,m,t⟩ := k.2
  refine ⟨g,m,?_⟩
  intro x u r w
  obtain ⟨_,l,v⟩ := t x u r w
  exact reverse_shared h.spine (h.sound _ _ _ l) (h.sound _ _ _ v)

theorem ReturnsCells.commute (k : MatchesStrip K e D) : Commute (KernelEdges K) := by
  obtain ⟨_,de,t⟩ := h.shared k
  exact (commute_abelian h.spine).mpr (shared_order h.spine h.anchor k.1 de t)

theorem ReturnsCells.complete (k : MatchesStrip K e D) (b : Bool) :
    Crosses (Dual (KernelEdges K) e b) D := by
  obtain ⟨_,de,t⟩ := h.shared k
  exact extend_cross h.spine h.anchor k.1 de t b

omit h in
theorem WholeTest.strip (w : WholeTest K e f o) : StripTest K e f o :=
  let ⟨_,k⟩ := w.2
  ⟨w.1,_,w.1.matches k⟩

omit h in
theorem StripTest.start (w : StripTest K e f o) : Start (KernelEdges K) e f o := by
  obtain ⟨h,_,k⟩ := w
  obtain ⟨_,de,t⟩ := h.shared k
  exact shared_start h.spine h.anchor k.1 de t

omit h in
theorem StripTest.loop (w : StripTest K e f o) (x : X) :
    LoopLabel (KernelEdges K) e f o x ↔ x=e :=
  ⟨loop_unique w.1.spine w.start.2.1,fun t => t.symm ▸ loop_seed _ _ _ _⟩

#print axioms MatchesStrip
#print axioms StripTest
#print axioms WholeTest
#print axioms ReturnsCells.matches
#print axioms ReturnsCells.shared
#print axioms ReturnsCells.commute
#print axioms ReturnsCells.complete
#print axioms WholeTest.strip
#print axioms StripTest.start
#print axioms StripTest.loop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
