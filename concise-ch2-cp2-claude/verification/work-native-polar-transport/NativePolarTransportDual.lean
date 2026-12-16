import NativePolarTransportSolution

/-! Supported solutions on the represented plane. Coverage and settling remain explicit. Every closed drawing in the earlier sense returns a pair on its original carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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

theorem exact_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedPolarTransport Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply OrbitPlane.exact_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_pencilOrbit.symm.trans supported_polarTransport) Iff.rfl

theorem Partners.solution (h : Partners K L e f o) :
    let p := h.1.spine
    let Q := FlagPlane (KernelEdges K) e f
    Cover Q (east p) → Settled Q (east p) →
    ClosedDrawing (Table K (Flag.point (Q:=KernelEdges K) (e:=e) (f:=f))) ∧
    ClosedDrawing (Table L (Flag.point (Q:=KernelEdges K) (e:=e) (f:=f))) ∧
    (∀ j, Generator Q (east p) j ↔ SupportedPolarTransport Q (east p) (north p) j) ∧
    (∀ j, Generator Q (east p) j → PolarTransportReport Q (east p) (north p) j) := by
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp h
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  intro _ _ cov s
  have closed {J} (b : Bool) (eq : Agree J (Dual (KernelEdges K) e b)) :
      ClosedDrawing (Table J (Flag.point (Q:=KernelEdges K) (e:=e) (f:=f))) :=
    closed_generation.mpr ⟨_,_,_,_,b,d,cov,s,fun x y z =>
      (eq _ _ _).trans ((dual_on_flags p a b x y z).symm.trans
        (AreaLaw.signed_ratio m.panel (m.bootstrap.clean _) b x y z).symm)⟩
  exact ⟨closed true k,closed false l,fun _ => (Continuity.supported_iff m cov s).trans
    (supported_continuity.symm.trans supported_polarTransport),
    fun _ g => polarTransport_report (generator_basis m cov s g).inputs⟩

theorem closed_solution (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ L, Polar.Closure K L e f o ∨ Polar.Closure L K e f o) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedPolarTransport Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedPolarTransport Q e f j) ∧
      (∀ j, Generator Q e j → PolarTransportReport Q e f j) := by
  obtain ⟨e,f,o,b,d,_,_,r,_,_,cov,s⟩ := h.read
  have p := d.spine
  have a := d.plane.anchor
  have c : Abelian (TableEdges K) e f := abelian_of_planar d.plane
  have m := (planar_iff.mp d.plane).mobile p.origin
  have gen (j) : Generator (TableEdges K) e j ↔ SupportedPolarTransport (TableEdges K) e f j :=
    (Continuity.supported_iff m cov s).trans (supported_continuity.symm.trans supported_polarTransport)
  obtain ⟨j,l,opp,ne,all⟩ := generator_pair m cov
  refine ⟨e,f,o,b,normalized p a,r,?_,⟨j,l,opp,ne,fun x => (gen x).symm.trans (all x)⟩,
    gen,fun _ g => polarTransport_report (generator_basis m cov s g).inputs⟩
  have val : Agree K (Dual (TableEdges K) e b) := fun x y z =>
    (r.replayQ x y z).trans (from_metric m (.inl r.quadrance) b x y z)
  cases b
  · exact ⟨_,.inr (regenerate p a c (fun _ _ _ => Iff.rfl) val).closure⟩
  · exact ⟨_,.inl (regenerate p a c val (fun _ _ _ => Iff.rfl)).closure⟩

#print axioms exact_table
#print axioms Partners.solution
#print axioms closed_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
