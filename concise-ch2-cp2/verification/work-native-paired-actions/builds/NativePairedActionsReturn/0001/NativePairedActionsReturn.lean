import NativePairedActionsReading
import NativePairedActionsLaws

/-! Either projection of the motion construction alone identifies the incidence and unit. Scan those directly without quantifying over possible spines, transversals or charts. -/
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

def Projected (K : X → X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  Agree A (fun x y q => ∃ t, Ratios K e f o x y q t) ∨
  Agree A (fun x y t => ∃ q, Ratios K e f o x y q t)

def Reconstitute (A : X → X → X → Prop) (x y z : X) :=
  ∃ u, Flow.UnitMark A u ∧ Scan (Flow.Contact A) u x y z

theorem Sound.projected (d : Sound K e f o) :
    Projected K e f o A ↔ Reading K A :=
  ⟨fun v => v.imp (fun h x y q => (h x y q).trans (d.distance x y q))
    (fun h x y t => (h x y t).trans (d.angle x y t)),
   fun v => v.imp (fun h x y q => (h x y q).trans (d.distance x y q).symm)
    (fun h x y t => (h x y t).trans (d.angle x y t).symm)⟩

variable (d : Input K e f o) (cov : Occupied K e o) (w : Projected K e f o A)
include d cov w

theorem Input.identify :
    Equivalent (KernelEdges K) (Flow.Contact A) ∧ (∀ x, Flow.UnitMark A x ↔ x=e) :=
  Polar.identify d.sound.spine d.sound.anchor (d.comm cov)
    ((d.sound.projected.mp w).imp
      (fun h x y z => (h x y z).trans (d.sound.readings.1 x y z))
      (fun h x y z => (h x y z).trans (d.sound.readings.2 x y z)))

theorem Input.scan :
    Agree (Reconstitute A) (Scan (KernelEdges K) e) := by
  obtain ⟨g,t⟩ := d.identify cov w
  exact fun x y z => (Flow.identify t (fun u => Scan (Flow.Contact A) u x y z)).trans
    (scan_under g e x y z).symm

theorem Input.reconstitute :
    Agree (Reconstitute A) (Reply K e f o) :=
  fun x y z => (d.scan cov w x y z).trans (d.1.reply x y z).symm

theorem Input.same :
    Agree (Reconstitute A) (Remeasure A) :=
  fun x y z => (d.reconstitute cov w x y z).trans
    ((d.decode cov (d.sound.projected.mp w)).2.2.2 x y z).symm

theorem Input.reflexive :
    Rebuilds (Reconstitute A) e f o :=
  rebuilds_iff.mpr (regenerate d.sound.spine d.sound.anchor (d.comm cov)
    (fun x y z => (d.scan cov w x y z).trans (scan_dual d.sound.spine x y z))
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1

theorem Input.feedback :
    let J := Reconstitute A
    Rebuilds J e f o ∧ Projected J e f o A ∧
    (∀ x y z, K x y z → J x y z) ∧
    ∀ L g i j, Rebuilds L g i j → Projected L g i j A → e=g ∧ o=j ∧ Agree J L := by
  have t := d.same cov w
  have l := d.reflexive cov w
  obtain ⟨_,r,c,u⟩ := d.unique cov (d.sound.projected.mp w)
  obtain ⟨q,s⟩ := read_change t.edges (fun x z => forall_congr' fun y => t x y z)
  refine ⟨l,l.input.sound.projected.mpr (r.imp
    (fun h x y z => (h x y z).trans (q x y z).symm)
    (fun h x y z => (h x y z).trans (s x y z).symm)),
    fun x y z k => (t x y z).mpr (c x y z k),?_⟩
  intro L g i j h a
  obtain ⟨m,n,b⟩ := u L g i j h (h.input.sound.projected.mp a)
  exact ⟨m,n,fun x y z => (t x y z).trans (b x y z)⟩

#print axioms Projected
#print axioms Reconstitute
#print axioms Sound.projected
#print axioms Input.identify
#print axioms Input.scan
#print axioms Input.reconstitute
#print axioms Input.same
#print axioms Input.reflexive
#print axioms Input.feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
