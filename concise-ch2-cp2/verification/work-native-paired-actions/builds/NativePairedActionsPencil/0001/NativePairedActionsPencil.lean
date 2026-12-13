import NativePairedActionsOrbit

/-! Changing the row and column indices together preserves the existence of a common neighbor. The orbit law makes every nonzero point of the marked line generate that same line. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : Frame K e f o)
include d


theorem Frame.pencil (ra : Radial (KernelEdges K) e a) (na : ¬ Origin (KernelEdges K) a) (x : X) :
    Radial (KernelEdges K) a x ↔ Radial (KernelEdges K) e x := by
  obtain ⟨M,N,h,ma,one⟩ := d.reach a ra na
  obtain ⟨b,mx⟩ := h.rows.onto x
  constructor
  · rintro (eq|away)
    · exact eq ▸ ra
    · apply d.image h mx
      right
      rintro ⟨y,l,r⟩
      obtain ⟨_,ny⟩ := h.cols.total y
      exact away ⟨_,(h.edge ma ny).mp l,(h.edge mx ny).mp r⟩
  · intro rx
    rcases d.image h.reverse (x:=x) (u:=b) mx rx with eq|away
    · obtain rfl := eq
      exact .inl (one _ mx)
    · right
      rintro ⟨y,l,r⟩
      obtain ⟨_,ny⟩ := h.cols.onto y
      exact away ⟨_,(h.edge ma ny).mpr l,(h.edge mx ny).mpr r⟩

theorem Frame.turn (hit : KernelEdges K x b) : KernelEdges K b x := by
  obtain ⟨_,_,g,u,ra,_⟩ := d.along.2 x
  obtain ⟨_,v⟩ := g.1 b
  exact (g.bridge.edge v u).mpr (d.reverse ra ((g.bridge.edge u v).mp hit))

theorem Frame.same (rb : Radial (KernelEdges K) e b) (l : KernelEdges K x b)
    (r : KernelEdges K y b) : Same (KernelEdges K) e x y := by
  have nb : ¬ Origin (KernelEdges K) b := fun z => z _ (d.turn l)
  have only {u t} (rt : Radial (KernelEdges K) e t) (ub : KernelEdges K u b)
      (ut : KernelEdges K u t) : b=t :=
    ((d.pencil rb nb t).mpr rt).resolve_right
      (fun ne => ne ⟨u,d.turn ub,d.turn ut⟩)
  intro t rt
  exact ⟨fun h => only rt l h ▸ r,fun h => only rt r h ▸ l⟩

#print axioms Frame.pencil
#print axioms Frame.turn
#print axioms Frame.same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
