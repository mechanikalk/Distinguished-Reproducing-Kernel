import NativeFactorsStrip

/-! A motion fixing the marks fixes every point on the first axis. Conjugating it by any swap gives rigidity on the other pencil. The local incidence tests now produce a single global exchange. -/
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

theorem follow_transport (d : Transport K D) (m : Transport K M) :
    Transport K (Chain D M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨j,u⟩ := d.1 x
    obtain ⟨_,v⟩ := m.1 j
    exact ⟨_,_,u,v⟩
  · intro y
    obtain ⟨x,w⟩ := m.2.1 y
    obtain ⟨_,u⟩ := d.2.1 x
    exact ⟨_,_,u,w⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,g⟩ z
  exact (d.2.2 a c z).trans (m.2.2 b g z)

variable (h : FactorStrip K e f o)
include h

theorem FactorStrip.axis_fix (s : Transport K S) (se : S e e) (sf : S f f)
    (r : Radial (Touches K o) e x) (t : S x y) : x=y := by
  have d := Transport.touches s o
  have fx := h.low x r
  have fy : Same (Touches K o) f o y := by
    intro a ra
    obtain ⟨_,u,_,b⟩ := d.flip.ray sf ra
    exact ⟨fun k => (h.origin _ k).elim,fun k => (h.origin _ ((fx _ b).mpr
      ((d.edge t u).mpr k))).elim⟩
  obtain ⟨_,g⟩ := h.2.2.2.2.1 x
  exact (h.2.2.2.1 x y _ g ((s.2.2 t se _).mp g) (link (flip fx) fy)).2.2 fx

theorem FactorStrip.rigid : AxesRigid (Touches K o) e f K := by
  intro S s se sf x y t
  obtain ⟨_,d,ef,fe⟩ := h.2.1.1
  have b := Transport.touches d o
  have j := transport_overlap d (follow_transport s d)
  have same : Same (Touches K o) f x y := by
    intro a ra
    obtain ⟨c,dc,_,rc⟩ := b.ray fe ra
    obtain ⟨u,su⟩ := s.1 a
    obtain ⟨v,dv⟩ := b.left u
    obtain rfl := h.axis_fix j ⟨f,fe,f,sf,fe⟩ ⟨e,ef,e,se,ef⟩ rc ⟨a,dc,u,su,dv⟩
    have eq := b.flip.same_row dv dc
    exact ((Transport.touches s o).edge t su).trans
      ⟨fun k => ((eq y).mp k.swap).swap,fun k => ((eq y).mpr k.swap).swap⟩
  obtain ⟨_,g⟩ := h.2.2.2.2.1 x
  exact (h.2.2.2.1 x y _ g ((s.2.2 t se _).mp g) same).1

theorem FactorStrip.exchange : ExchangeAxes (Touches K o) e f :=
  local_swap (fun t => t.swap) (fun _ m => Transport.touches m o) h.rigid h.2.1

#print axioms follow_transport
#print axioms FactorStrip.axis_fix
#print axioms FactorStrip.rigid
#print axioms FactorStrip.exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
