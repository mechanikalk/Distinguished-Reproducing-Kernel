import NativeTranslationDual

/-! Slot reversals compose to label-preserving transports. If one reversal exists, every transport factors into two reversals up to incidence rows. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def Crosses (K : X → X → X → Prop) (D : X → X → Prop) :=
  (∀ x, ∃ u, D x u) ∧ (∀ u, ∃ x, D x u) ∧
    ∀ {x y u v}, D x u → D y v → ∀ z, K x y z ↔ K v u z

def Exchangeable (K : X → X → X → Prop) := ∃ D, Crosses K D

theorem Crosses.flip (d : Crosses K D) : Crosses K (Reverse D) :=
  ⟨d.2.1,d.1,fun a b z => (d.2.2 b a z).symm⟩

theorem Crosses.chain (d : Crosses K D) (m : Crosses K M) : Transport K (Chain D M) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · obtain ⟨u,g⟩ := d.1 x
    obtain ⟨w,t⟩ := m.1 u
    exact ⟨w,u,g,t⟩
  · obtain ⟨u,g⟩ := m.2.1 x
    obtain ⟨w,t⟩ := d.2.1 u
    exact ⟨w,u,t,g⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,r,s⟩ z
  exact (d.2.2 a r z).trans (m.2.2 s b z)

theorem Crosses.after (d : Crosses K D) (m : Transport K M) : Crosses K (Chain M D) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · obtain ⟨u,g⟩ := m.1 x
    obtain ⟨w,t⟩ := d.1 u
    exact ⟨w,u,g,t⟩
  · obtain ⟨u,g⟩ := d.2.1 x
    obtain ⟨w,t⟩ := m.2.1 u
    exact ⟨w,u,t,g⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,r,s⟩ z
  exact (m.2.2 a r z).trans (d.2.2 b s z)

theorem Crosses.before (d : Crosses K D) (m : Transport K M) : Crosses K (Chain D M) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · obtain ⟨u,g⟩ := d.1 x
    obtain ⟨w,t⟩ := m.1 u
    exact ⟨w,u,g,t⟩
  · obtain ⟨u,g⟩ := m.2.1 x
    obtain ⟨w,t⟩ := d.2.1 u
    exact ⟨w,u,t,g⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,r,s⟩ z
  exact (d.2.2 a r z).trans (m.2.2 s b z)

theorem Crosses.factor (d : Crosses K D) (m : Transport K M) (x y : X) :
    SaturateRows (KernelEdges K) M x y ↔
      SaturateRows (KernelEdges K) (Chain (Chain M D) (Reverse D)) x y := by
  have sub {z} (t : M x z) : Chain (Chain M D) (Reverse D) x z := by
    obtain ⟨w,h⟩ := d.1 z
    exact ⟨w,⟨z,t,h⟩,h⟩
  refine ⟨fun ⟨z,t,r⟩ => ⟨z,sub t,r⟩,?_⟩
  rintro ⟨z,t,r⟩
  obtain ⟨w,g⟩ := m.1 x
  have row := ((d.after m).chain d.flip).bridge.same_row (sub g) t
  exact ⟨w,g,fun u => (row u).trans (r u)⟩

theorem Exchangeable.factor (h : Exchangeable K) (m : Transport K M) :
    ∃ D N, Crosses K D ∧ Crosses K N ∧ ∀ x y, SaturateRows (KernelEdges K) M x y ↔
      SaturateRows (KernelEdges K) (Chain D N) x y := by
  obtain ⟨_,d⟩ := h
  exact ⟨_,_,d.after m,d.flip,d.factor m⟩

theorem crosses_agree (h : Agree K L) : Crosses K D ↔ Crosses L D :=
  ⟨fun d => ⟨d.1,d.2.1,fun a b z => (h _ _ z).symm.trans ((d.2.2 a b z).trans (h _ _ z))⟩,
   fun d => ⟨d.1,d.2.1,fun a b z => (h _ _ z).trans ((d.2.2 a b z).trans (h _ _ z).symm)⟩⟩

theorem exchangeable_agree (h : Agree K L) : Exchangeable K ↔ Exchangeable L :=
  exists_congr fun _ => crosses_agree h

#print axioms Crosses
#print axioms Exchangeable
#print axioms Crosses.flip
#print axioms Crosses.chain
#print axioms Crosses.after
#print axioms Crosses.before
#print axioms Crosses.factor
#print axioms Exchangeable.factor
#print axioms crosses_agree
#print axioms exchangeable_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
