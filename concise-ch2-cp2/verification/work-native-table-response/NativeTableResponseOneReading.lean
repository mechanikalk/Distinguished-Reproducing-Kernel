import NativeTableResponseReturnMap

/-! One shared reading identifies the contact relation, origin, unit and the entire fixed output. The transverse marks can differ. -/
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

def Reading (K A : X → X → X → Prop) :=
  Agree A (ReadQ K) ∨ Agree A (ReadS K)

theorem MotionData.identify (d : MotionData K e f o) (v : Reading K A) :
    Equivalent (KernelEdges K) (Flow.Contact A) ∧ (∀ x, Flow.UnitMark A x ↔ x=e) :=
  Polar.identify d.spine d.anchor d.comm
    (v.imp (fun h x y z => (h x y z).trans (d.readings.1 x y z))
      (fun h x y z => (h x y z).trans (d.readings.2 x y z)))

theorem MotionData.shared (d : MotionData K e f o) (v : Reading K A)
    (l : MotionData L g i j) (w : Reading L A) :
    e=g ∧ o=j ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
      Agree (FromQuadrance K) (FromSpread L) := by
  obtain ⟨q,u⟩ := d.identify v
  obtain ⟨s,t⟩ := l.identify w
  obtain rfl := (t e).mp ((u e).mpr rfl)
  have eq : Equivalent (KernelEdges K) (KernelEdges L) := fun x y => (q x y).trans (s x y).symm
  exact ⟨rfl,l.spine.pin ((eq.origin o).mp d.spine.origin),eq,
    fun x y z => (d.quadrance x y z).trans
      ((eq.dual e true x y z).trans (l.spread x y z).symm)⟩

theorem MotionData.unique (d : MotionData K e f o) (v : Reading K A) :
    let J := Remeasure A
    MotionData J e f o ∧ Reading J A ∧ Agree J (FromQuadrance J) ∧ Agree J (FromSpread J) ∧
      ∀ L g i j, MotionData L g i j → Reading L A →
        (Agree L (FromQuadrance L) ∨ Agree L (FromSpread L)) →
        e=g ∧ o=j ∧ Agree J L := by
  have r := (d.decode v).2.2.2
  obtain ⟨t,q,s⟩ := d.repeat r
  obtain ⟨_,_,a,b⟩ := d.projection r
  refine ⟨t,v.imp (fun h x y z => (h x y z).trans (a x y z))
    (fun h x y z => (h x y z).trans (b x y z)),q,s,?_⟩
  intro L g i j l w m
  have p := m.elim (l.fixed l.quadrance).mpr (l.fixed l.spread).mpr
  obtain ⟨ue,oo,_,_⟩ := d.shared v l w
  exact ⟨ue,oo,fun x y z => ((l.decode w).2.2.2 x y z).trans (p.agree x y z).symm⟩

theorem MotionData.pair (d : MotionData K e f o) (v : Reading K A) :
    ∃ L, Polar.Closure (Remeasure A) L e f o ∧
      ∀ B, Polar.Closure (Remeasure A) B e f o → Agree B L :=
  Polar.bootstrap.mp (pencil_data_iff.mp (d.projection (d.decode v).2.2.2).1)

#print axioms Reading
#print axioms MotionData.identify
#print axioms MotionData.shared
#print axioms MotionData.unique
#print axioms MotionData.pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
