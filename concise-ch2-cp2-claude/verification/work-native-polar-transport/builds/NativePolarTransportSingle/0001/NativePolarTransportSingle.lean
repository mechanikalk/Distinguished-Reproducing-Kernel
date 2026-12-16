import NativePolarTransportScalars
import NativePolarTransportSymmetry

/-! One measurement on the common point carrier determines the unit, origin and both labeled tables. The recovered pair satisfies the same tests again. -/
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

structure FromOne (K L A : X → X → X → Prop) (e f o : X) : Prop where
  incidence : Equivalent (KernelEdges K) (Flow.Contact A)
  unit : ∀ x, Flow.UnitMark A x ↔ x=e
  geometry : ∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas (KernelEdges K) e f true x y q t
  arithmetic : Flow.Arithmetic (KernelEdges K) e A
  areas : AreaArithmetic (KernelEdges K) e f A
  compact : Agree K (Flow.Signed A true)
  reciprocal : Agree L (Flow.Signed A false)
  repeatPair : Partners (Flow.Signed A true) (Flow.Signed A false) e f o

theorem Partners.single (h : Partners K L e f o) (ch : Flow.Channel (KernelEdges K) e A) :
    FromOne K L A e f o := by
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp h
  obtain ⟨u,v⟩ := identify p a c ch
  obtain ⟨r,g⟩ := decode p a c ch
  exact ⟨u,v,g,r,direct_area_arithmetic p a r,
    fun x y z => (k x y z).trans (r.signed true x y z).symm,
    fun x y z => (l x y z).trans (r.signed false x y z).symm,
    regenerate p a c (r.signed true) (r.signed false)⟩

variable {C : X → X → X → Prop}

theorem FromOne.determines (h : FromOne K L A e f o) (k : FromOne B C A g i j) :
    e=g ∧ o=j ∧ Agree K B ∧ Agree L C :=
  ⟨(k.unit e).mp ((h.unit e).mpr rfl),k.repeatPair.1.spine.pin h.repeatPair.1.spine.origin,
    fun x y z => (h.compact x y z).trans (k.compact x y z).symm,
    fun x y z => (h.reciprocal x y z).trans (k.reciprocal x y z).symm⟩

theorem Partners.determined (h : Partners K L e f o) (r : Partners B C g i j)
    (u : Flow.Channel (KernelEdges K) e A) (v : Flow.Channel (KernelEdges B) g A) :
    e=g ∧ o=j ∧ Agree K B ∧ Agree L C :=
  (h.single u).determines (r.single v)

theorem Partners.read (h : Partners K L e f o) :
    FromOne K L (ReadQ K) e f o ∧ FromOne K L (ReadS K) e f o ∧
    FromOne K L (ReadQ L) e f o ∧ FromOne K L (ReadS L) e f o ∧
    FromOne K L (AreaQuadrance (KernelEdges K) e f true) e f o ∧
    FromOne K L (AreaSpread (KernelEdges K) e f true) e f o := by
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp h
  obtain ⟨q,s⟩ := read_both p a c true k
  obtain ⟨u,v⟩ := read_both p a c false l
  obtain ⟨b,d⟩ := gram_channels p a
  exact ⟨h.single (.inl q),h.single (.inr s),h.single (.inl u),h.single (.inr v),
    h.single b,h.single d⟩

#print axioms FromOne
#print axioms Partners.single
#print axioms FromOne.determines
#print axioms Partners.determined
#print axioms Partners.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
