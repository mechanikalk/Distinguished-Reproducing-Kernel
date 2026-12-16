import NativePairedActionsEdges
import NativePairedActionsRelabel

/-! Rereading a sound partial table preserves its entire incidence structure and its constant rows. This already implies idempotence, before any extra coverage or multiplication law. -/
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

theorem Sound.edges (d : Sound K e f o) :
    Equivalent (KernelEdges K) (KernelEdges (Reread K)) :=
  fun x y => (scan_edges d.spine d.anchor x y).trans (d.reread.edges x y).symm

theorem Sound.rows (d : Sound K e f o) (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Reread K) x z := by
  refine ⟨fun h y => d.2 x y z (h y),?_⟩
  intro h
  obtain ⟨w,rfl⟩ := (scan_constant d.spine d.anchor x z).mp
    (fun y => (d.reread _ _ _).mp (h y))
  exact (d.spine.pin w).symm ▸ d.row

theorem Sound.repeat (d : Sound K e f o) : Agree (Reread K) (Reread (Reread K)) :=
  reread_under d.edges d.rows

theorem Sound.preserved (d : Sound K e f o) :
    Agree (ReadQ K) (ReadQ (Reread K)) ∧ Agree (ReadS K) (ReadS (Reread K)) :=
  read_change d.edges d.rows

theorem Sound.recover (d : Sound K e f o) (x y : X) :
    AxisValue (KernelEdges K) e (Reread K x y) := by
  obtain ⟨_,r,h,u⟩ := scan_total d.spine x y
  exact ⟨_,r,(d.reread _ _ _).mpr h,fun _ v => u _ ((d.reread _ _ _).mp v)⟩

theorem Sound.unique (d : Sound K e f o) (h : Equivalent (KernelEdges K) (KernelEdges L))
    (r : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z) (l : Agree L (Reread L)) :
    Agree (Reread K) L :=
  fun x y z => (reread_under h r x y z).trans (l x y z).symm

theorem Sound.only (d : Sound K e f o) :
    ∃ J, (∀ x y z, K x y z → J x y z) ∧ Equivalent (KernelEdges K) (KernelEdges J) ∧
      (∀ x z, ConstantRow K x z ↔ ConstantRow J x z) ∧ Agree J (Reread J) ∧
      ∀ L, Equivalent (KernelEdges K) (KernelEdges L) →
        (∀ x z, ConstantRow K x z ↔ ConstantRow L x z) → Agree L (Reread L) → Agree J L :=
  ⟨_,d.2,d.edges,d.rows,d.repeat,fun _ h r l => d.unique h r l⟩

#print axioms Sound.edges
#print axioms Sound.rows
#print axioms Sound.repeat
#print axioms Sound.preserved
#print axioms Sound.recover
#print axioms Sound.unique
#print axioms Sound.only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
