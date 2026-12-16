import NativeProjectiveBalanceCorrespondence

/-! The reduced return law characterizes exactly the image of extraction on full solutions, up to pointwise agreement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

theorem induced_frame (d : Datum L e f o)
    (g : Equivalent (KernelEdges L) (KernelEdges K))
    (t : ∀ S, Transport L S → Transport K S)
    (a : ∀ M N, Action L o M N → Action K o M N) : Frame K e f o := by
  have actions (M N) : Action L o M N ↔ Action K o M N := ⟨a M N,lift_action d g⟩
  have frame := datum_frame d
  have site := site_under g t d.1
  obtain ⟨u,ru,hit⟩ := frame.meeting
  refine ⟨(g.origin _).mp frame.origin,⟨u,(g.radial _ _).mp ru,(g _ _).mp hit⟩,
    fun x => (g _ _).symm.trans ((frame.reciprocity x).trans (g _ _)),
    (g.same _ _ _).mp frame.transverse,?_,?_,site.2.2.2,site.2.2.1,?_,?_⟩
  · intro _ _ r s h
    exact frame.distinguish _ _ ((g.radial _ _).mpr r) ((g.same _ _ _).mpr s)
      ((g.same _ _ _).mpr h)
  · intro x
    exact (frame.observe x).imp (g.same _ _ _).mp (fun ⟨_,r,t⟩ =>
      ⟨_,(g.radial _ _).mp r,(g _ _).mp t⟩)
  · intro x
    exact (g.radial _ _).symm.trans ((frame.orbit x).trans (or_congr (g.origin _)
      (exists_congr fun M => exists_congr fun N => and_congr (actions M N) Iff.rfl)))
  · intro M N h
    exact (actions N M).mp (frame.swap M N ((actions M N).mpr h))

theorem Fixed.seed (d : Fixed L e f o) (h : Agree K (Extract L)) : Returns K := by
  have i : Agree (Extract L) K := fun _ _ _ => (h _ _ _).symm
  have g : Equivalent (KernelEdges L) (KernelEdges K) :=
    fun x y => (extract_edges L x y).trans (i.edges x y)
  have m := induced_frame (fixed_datum.mp d) g (fun S t => by
    have u : Transport (Extract L) S := filter_transport _ t
    exact ⟨u.1,u.2.1,fun a b z => (h _ _ _).trans ((u.2.2 a b z).trans (i _ _ _))⟩)
    (fun M N a => action_under i ((d.actions M N).mp a))
  have scan := walk_scan m (anchor_under g d.admits.anchor)
  have w : Agree L (Walk K e f o) := fun x y z => (d.2 x y z).trans
    ((walk_scan d.1 d.admits.anchor x y z).trans
      ((scan_under g e x y z).trans (scan x y z).symm))
  have b : Admits K e f o := ⟨m,fun x y z k => (w x y z).mp ((h x y z).mp k).1⟩
  have l : Agree L (Expand K) := fun x y z => (w x y z).trans (b.expand x y z).symm
  refine ⟨b.markable,fun x y z => (h x y z).trans (extract_under l x y z),?_⟩
  intro u v r M N a
  obtain ⟨rfl,rfl⟩ := b.input.sound.constant _ r
  exact action_under l (lift_action (fixed_datum.mp d) g a)

theorem returns_iff :
    Returns K ↔ ∃ L, Recovered L ∧ Agree K (Extract L) :=
  ⟨fun h => ⟨_,h.recovers,h.2.1⟩,fun ⟨_,⟨_,_,_,d⟩,i⟩ => d.seed i⟩

#print axioms induced_frame
#print axioms Fixed.seed
#print axioms returns_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
