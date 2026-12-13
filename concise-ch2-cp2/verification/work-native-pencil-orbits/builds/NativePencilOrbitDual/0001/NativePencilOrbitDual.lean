import NativePencilOrbitSolution

/-! The operational test and the supported solution give the same acceptance criterion. The selection of the two orientations requires the extra coverage and settling tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
      SupportedPencilOrbit Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply (closed_iff.trans AreaLaw.exact_table).trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_area.symm.trans supported_pencilOrbit) Iff.rfl

theorem closed_generation : ClosedDrawing K ↔
    ∃ Q e f o b, Drawing Q e f o ∧ Cover Q e ∧ Settled Q e ∧ Agree K (SignedRatio Q e f b) := by
  apply (closed_iff.trans generated_by_area).trans
  constructor
  · rintro ⟨_,_,_,_,d,rest⟩
    obtain ⟨_,ho⟩ := d.frame.origin
    exact ⟨_,_,_,_,_,drawing_iff.mpr ⟨d,ho⟩,rest⟩
  · rintro ⟨_,_,_,_,_,d,rest⟩
    exact ⟨_,_,_,_,d.plane,rest⟩

theorem Paired.solution (h : Paired K L e f o) (cov : Cover (KernelEdges K) e)
    (s : Settled (KernelEdges K) e) :
    ClosedDrawing K ∧ ClosedDrawing L ∧
    ∀ j, Generator (KernelEdges K) e j ↔ SupportedPencilOrbit (KernelEdges K) e f j := by
  obtain ⟨ho,d,a,b⟩ := paired_iff.mp h
  have m := (planar_iff.mp d).mobile ho
  exact ⟨closed_generation.mpr ⟨_,_,_,_,true,h.1.drawing,cov,s,fun x y z =>
      (a x y z).trans (signed_ratio m.panel (m.bootstrap.clean e) true x y z).symm⟩,
    closed_generation.mpr ⟨_,_,_,_,false,h.1.drawing,cov,s,fun x y z =>
      (b x y z).trans (signed_ratio m.panel (m.bootstrap.clean e) false x y z).symm⟩,
    fun _ => (Continuity.supported_iff m cov s).trans (supported_continuity.symm.trans supported_pencilOrbit)⟩

theorem ClosedDrawing.solution (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Drawing Q e f o ∧ Recovered Q e f o ∧ AreaReplay Q e b K ∧
      Readings Q e f (ReadQ K) ∧ Readings Q e f (ReadS K) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedPencilOrbit Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedPencilOrbit Q e f j) ∧
      (∀ j, Generator Q e j → PencilOrbitReport Q e f j) ∧
      ¬ OneSide (Transposed K) := by
  obtain ⟨e,f,o,b,d,u,_,r,q,t,cov,s⟩ := h.read
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have test (x) : Generator (TableEdges K) e x ↔ SupportedPencilOrbit (TableEdges K) e f x :=
    (Continuity.supported_iff m cov s).trans (supported_continuity.symm.trans supported_pencilOrbit)
  obtain ⟨j,l,opp,ne,all⟩ := generator_pair m cov
  exact ⟨e,f,o,b,d,u,r,q,t,⟨j,l,opp,ne,fun x => (test x).symm.trans (all x)⟩,test,
    fun _ g => pencilOrbit_report (generator_basis m cov s g).inputs,
    fun k => (symmetry_limit (closed_iff.mp h)).2.2.2.2.2 (one_side_iff.mp k)⟩

#print axioms exact_table
#print axioms closed_generation
#print axioms Paired.solution
#print axioms ClosedDrawing.solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
