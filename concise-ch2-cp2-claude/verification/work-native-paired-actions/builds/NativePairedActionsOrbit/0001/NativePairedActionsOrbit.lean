import NativePairedActionsFrame

/-! The orbit law recovers the marked pencil. Interchanging rows and columns propagates incidence reciprocity from the unit. -/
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : Frame K e f o)
include d


theorem Frame.unit : ¬ Origin (KernelEdges K) e := by
  obtain ⟨_,_,h⟩ := d.meeting
  exact fun hz => hz _ ((d.reciprocity _).mpr h)

theorem Frame.exchange : ExchangeAxes (KernelEdges K) e f := by
  obtain ⟨_,h,u,v,c⟩ := d.along.1
  exact ⟨_,h.bridge,u,v,fun _ _ g r => c _ _ g r⟩

theorem Frame.upright : ¬ Origin (KernelEdges K) f := by
  obtain ⟨_,h,u,_⟩ := d.exchange
  exact fun z => d.unit ((h.origin u).mpr z)

theorem Frame.pin (hx : Origin (KernelEdges K) x) : x=o := by
  have same (k) : Same (KernelEdges K) k o x :=
    fun t _ => ⟨fun h => (d.origin _ h).elim,fun h => (hx _ h).elim⟩
  exact (d.distinguish o x (zero_axis d.origin) (same f) (same e)).symm

theorem Frame.member (ra : Radial (KernelEdges K) e a) (na : ¬ Origin (KernelEdges K) a) :
    ∃ M N, Action K o M N ∧ M e a := ((d.orbit a).mp ra).resolve_left na

theorem Frame.image (h : Action K o M N) (mx : M x u) (rx : Radial (KernelEdges K) e x) :
    Radial (KernelEdges K) e u := by
  apply (d.orbit _).mpr
  rcases (d.orbit _).mp rx with hx|⟨_,_,j,ea⟩
  · exact .inl ((h.origin mx).mp hx)
  · exact .inr ⟨_,_,j.compose h,x,ea,mx⟩

theorem Frame.bottom (rx : Radial (KernelEdges K) e x) : Same (KernelEdges K) f o x := by
  rcases (d.orbit _).mp rx with hx|⟨_,_,h,ex⟩
  · exact (d.pin hx).symm ▸ (ident : Same (KernelEdges K) f o o)
  · exact (h.rows.compare d.upright h.left ex).mp d.transverse

theorem Frame.reach : Reach K e o := by
  intro a ra na
  obtain ⟨_,_,h,ea⟩ := d.member ra na
  exact ⟨_,_,h,ea,fun b eb => d.distinguish a b ra (d.bottom (d.image h eb (.inl rfl)))
    ((h.rows.compare d.unit ea eb).mp ident)⟩

theorem Frame.reverse (ra : Radial (KernelEdges K) e a) (hit : KernelEdges K a x) :
    KernelEdges K x a := by
  obtain ⟨M,N,h,ma⟩ := d.member ra (fun z => z _ hit)
  obtain ⟨_,ny⟩ := h.cols.onto x
  exact ((d.swap M N h).edge ny ma).mp ((d.reciprocity _).mp ((h.edge ma ny).mpr hit))

#print axioms Frame.unit
#print axioms Frame.exchange
#print axioms Frame.upright
#print axioms Frame.pin
#print axioms Frame.member
#print axioms Frame.image
#print axioms Frame.bottom
#print axioms Frame.reach
#print axioms Frame.reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
