import NativePairedActionsReturn

/-! Calculate directly on the reconstructed table. Any frame with the detected unit gives the same operations, even when the original table was partial. -/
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

def From (A : X → X → X → Prop) (P : X → X → X → Prop) :=
  ∃ u v c, Flow.UnitMark A u ∧ Frame (Reconstitute A) u v c ∧ P u v c

def Calculates (K : X → X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  let J := Reconstitute A
  (∀ x y z, From A (fun u v c => ShiftBy (KernelEdges J) u v c x y z) ↔
    ShiftBy (KernelEdges K) e f o x y z) ∧
  (∀ x y z, From A (fun u v c => Subtract J u v c x y z) ↔ Subtract K e f o x y z) ∧
  (∀ x y z, From A (fun u _ c => Apply J u c x y z) ↔ Apply K e o x y z) ∧
  (∀ x n z, From A (fun u v c => Raise J u v c x n z) ↔ Raise K e f o x n z) ∧
  (∀ x y z, From A (fun u _ c => Conjunction J u c x y z) ↔ Conjunction K e o x y z) ∧
  (∀ x y z, From A (fun u v c => Disjunction J u v c x y z) ↔ Disjunction K e f o x y z) ∧
  (∀ x y, From A (fun u _ c => Reciprocal J u c x y) ↔ Reciprocal K e o x y)

variable (d : Input K e f o) (cov : Occupied K e o) (view : Projected K e f o A)
include d cov view

theorem Input.edges :
    Equivalent (KernelEdges K) (KernelEdges (Reconstitute A)) :=
  fun x y => (scan_edges d.sound.spine d.sound.anchor x y).trans
    ((d.scan cov view).edges x y).symm

theorem Input.from_iff {T : X → X → X → Prop} {P : Prop}
    (r : ∀ v, Frame (Reconstitute A) e v o → (T e v o ↔ P)) : From A T ↔ P := by
  have t := (d.identify cov view).2
  have h := (d.reflexive cov view).1
  constructor
  · rintro ⟨u,v,c,m,l,a⟩
    obtain rfl := (t u).mp m
    obtain rfl := h.pin l.origin
    exact (r v l).mp a
  · exact fun a => ⟨_,_,_,(t _).mpr rfl,h,(r _ h).mpr a⟩

theorem Input.calculates : Calculates K e f o A := by
  have g := d.edges cov view
  have p := d.1.operations
  refine ⟨fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y z => d.from_iff cov view (fun v h => ?_),
    fun x y => d.from_iff cov view (fun v h => ?_)⟩
  · exact (h.operations.plus x y z).trans
      ((g.plus e x y z).symm.trans (p.plus x y z).symm)
  · exact (h.operations.minus x y z).trans
      ((g.minus e x y z).symm.trans (p.minus x y z).symm)
  · exact (h.operations.times x y z).trans
      ((g.times e x y z).symm.trans (p.times x y z).symm)
  · exact (h.operations.powers x y z).trans
      ((g.exponent e x y z).symm.trans (p.powers x y z).symm)
  · exact (h.operations.both x y z).trans
      ((g.both e x y z).symm.trans (p.both x y z).symm)
  · exact (h.operations.either x y z).trans
      ((g.either e x y z).symm.trans (p.either x y z).symm)
  · exact (h.operations.inverse x y).trans
      ((g.inverse e x y).symm.trans (p.inverse x y).symm)

theorem Input.both_readings (x y q t : X) :
    Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t :=
  ((d.decode cov (d.sound.projected.mp view)).2.2.1 x y q t).trans
    ((direct_gram d.sound.spine d.sound.anchor true x y q t).trans
      (d.sound.ratios x y q t).symm)

#print axioms From
#print axioms Calculates
#print axioms Input.edges
#print axioms Input.from_iff
#print axioms Input.calculates
#print axioms Input.both_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
