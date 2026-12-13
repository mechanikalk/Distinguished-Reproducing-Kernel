import NativeTableResponseCandidate
import NativeTableResponseLimits

/-! Both projective readings give exactly the same table. It has the original incidences and readings, and is the only calibrated output at the given unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem Candidate.converge (d : Candidate K e f o) : Agree (FromQuadrance K) (FromSpread K) :=
  fun x y z => (d.quadrance x y z).trans (d.spread x y z).symm

theorem Candidate.project (d : Candidate K e f o) (v : Agree L (Dual (KernelEdges K) e true)) :
    PencilData L e f o ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
    Agree (ReadQ K) (ReadQ L) ∧ Agree (ReadS K) (ReadS L) := by
  obtain ⟨q,s⟩ := read_both d.spine d.anchor d.comm true v
  exact ⟨pencil_data_iff.mpr (regenerate d.spine d.anchor d.comm v
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1,
    fun x y => (dual_edges d.spine d.anchor d.comm x y).trans (v.edges x y).symm,
    fun x y z => (d.readings.1 x y z).trans (q x y z).symm,
    fun x y z => (d.readings.2 x y z).trans (s x y z).symm⟩

theorem Candidate.target (d : Candidate K e f o) (k : PencilData L e g i)
    (h : Equivalent (KernelEdges K) (KernelEdges L)) :
    Agree (FromQuadrance K) L ∧ Agree (FromSpread K) L := by
  have v : Agree (Dual (KernelEdges K) e true) L :=
    fun x y z => (h.dual e true x y z).trans (k.agree x y z).symm
  exact ⟨fun x y z => (d.quadrance x y z).trans (v x y z),
    fun x y z => (d.spread x y z).trans (v x y z)⟩

theorem Candidate.diagonal (d : Candidate K e f o) (v : Agree L (Dual (KernelEdges K) e true)) :
    (∃ z, K e e z ∧ L e e z) ↔ PencilData K e f o := by
  constructor
  · rintro ⟨z,k,l⟩
    have u := agrees_uniform d.spine d.anchor d.comm v
    refine free_iff.mp ⟨d.1.1,d.1.2.1,d.1.2.2.1,⟨z,k⟩,?_⟩
    intro w j
    obtain rfl := d.2 e e z w k j
    exact u.2 e e z e f l (unit_area d.spine)
  · intro h
    obtain ⟨z,k⟩ := d.1.2.2.2
    exact ⟨z,k,(v _ _ _).mpr ((h.agree _ _ _).mp k)⟩

#print axioms Candidate.converge
#print axioms Candidate.project
#print axioms Candidate.target
#print axioms Candidate.diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
