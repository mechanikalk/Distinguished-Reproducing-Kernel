import NativeRelationalFrameArithmetic
import NativeRelationalFramePartial

/-! An input need only pass the response tests. Recover both measurements and all seven operation graphs on that same input. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

variable (d : Responds K e f o)
include d

theorem Responds.reach : Reach (Walk K e f o) e o := (datum_frame d.datum).reach

theorem Responds.operations : Operations K e f o :=
  operations_change d.1.spine d.edges d.1.reach d.reach (datum_frame d.datum).operations

theorem Responds.ratios (x y q t : X) :
    Ratios K e f o x y q t ↔ Ratios (Walk K e f o) e f o x y q t :=
  ratios_change d.1.spine d.edges d.1.reach d.reach x y q t

theorem Responds.metric (x y q t : X) :
    Ratios K e f o x y q t ↔ Projective.metric (KernelEdges K) e true x y q t := by
  have p := d.1.spine
  have m := mask_frame p d.1.reach (common_incidence p d.2.1)
  have g := mask_edges p
  exact (ratios_change p g d.1.reach m.reach x y q t).trans
    ((frame_ratios m (anchor_under g d.anchor) x y q t).trans
      ((measure_direct m.spine (anchor_under g d.anchor) true x y q t).symm.trans
        ((measure_under g true).symm.trans (measure_direct p d.anchor true x y q t))))

theorem Responds.measures (x y : X) :
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ a b, Ratios K e f o x y a b → a=q ∧ b=t := by
  obtain ⟨_,_,h,j,u⟩ := (datum_sound d.datum).measurements x y
  exact ⟨_,_,(d.ratios _ _ _ _).mpr h,(shift_change d.1.spine d.edges _ _ _).mpr j,
    fun a b k => u _ _ ((d.ratios _ _ _ _).mp k)⟩

theorem Responds.projected :
    Projected K e f o A ↔ Projected (Walk K e f o) e f o A := by
  have q (x y z : X) := exists_congr fun t => d.ratios x y z t
  have t (x y z : X) := exists_congr fun q => d.ratios x y q z
  constructor
  · exact fun h => h.imp (fun a x y z => (a x y z).trans (q x y z))
      (fun a x y z => (a x y z).trans (t x y z))
  · exact fun h => h.imp (fun a x y z => (a x y z).trans (q x y z).symm)
      (fun a x y z => (a x y z).trans (t x y z).symm)

theorem Responds.decode (v : Projected K e f o A) :
    Calculates K e f o A ∧ Agree (Walk K e f o) (Reconstitute A) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) := by
  have m := fixed_datum.mpr d.datum
  have j := m.stable.arithmetic (d.projected.mp v)
  exact ⟨calculation_change d.1.spine d.edges d.1.reach d.reach j.1,
    j.2.2.2.mpr m,fun x y q t => (j.2.2.1 x y q t).trans (d.ratios _ _ _ _).symm⟩

theorem Responds.both :
    Calculates K e f o (Projective.quadrance (KernelEdges K) e true) ∧
    Calculates K e f o (Projective.spread (KernelEdges K) e true) :=
  ⟨(d.decode (.inl fun x y q => exists_congr fun t => (d.metric x y q t).symm)).1,
    (d.decode (.inr fun x y t => exists_congr fun q => (d.metric x y q t).symm)).1⟩

#print axioms Responds.reach
#print axioms Responds.operations
#print axioms Responds.ratios
#print axioms Responds.metric
#print axioms Responds.measures
#print axioms Responds.projected
#print axioms Responds.decode
#print axioms Responds.both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
