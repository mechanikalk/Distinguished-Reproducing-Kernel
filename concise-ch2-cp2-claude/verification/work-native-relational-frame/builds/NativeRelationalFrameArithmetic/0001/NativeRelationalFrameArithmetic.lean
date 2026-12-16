import NativeRelationalFrameCoarse

/-! Pointwise agreement of incidence and reach on both sides suffice for transporting the seven operation graphs. Exponents travel by the same closure as powers. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q M : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {L A : X → X → X → Prop}
variable (p : Spine (KernelEdges K) e f o) (g : Equivalent (KernelEdges K) (KernelEdges L))
include p g

theorem step_mark_change (n : X) : StepMark K e f o n ↔ StepMark L e f o n :=
  ⟨fun h P init next => h P init fun i j prev u => next i j prev ((shift_change p g i e j).mp u),
   fun h P init next => h P init fun i j prev u => next i j prev ((shift_change p g i e j).mpr u)⟩

theorem subtract_change (x y z : X) : Subtract K e f o x y z ↔ Subtract L e f o x y z :=
  shift_change p g y z x

variable (r : Reach K e o) (s : Reach L e o)
include r s

theorem raise_change (x n z : X) : Raise K e f o x n z ↔ Raise L e f o x n z := by
  refine and_congr (g.radial e x) ⟨?_,?_⟩
  · exact fun h R init next => h R init fun i j a b prev inc mul =>
      next i j a b prev ((shift_change p g i e j).mp inc) ((apply_change p g r s a x b).mp mul)
  · exact fun h R init next => h R init fun i j a b prev inc mul =>
      next i j a b prev ((shift_change p g i e j).mpr inc) ((apply_change p g r s a x b).mpr mul)

theorem bit_change (x : X) : BitPoint K e o x ↔ BitPoint L e o x :=
  apply_change p g r s x x x

theorem conjunction_change (x y z : X) : Conjunction K e o x y z ↔ Conjunction L e o x y z :=
  and_congr (bit_change p g r s x) (and_congr (bit_change p g r s y) (apply_change p g r s x y z))

theorem disjunction_change (x y z : X) : Disjunction K e f o x y z ↔ Disjunction L e f o x y z :=
  and_congr (bit_change p g r s x) (and_congr (bit_change p g r s y)
    (exists_congr fun a => exists_congr fun b =>
      and_congr (shift_change p g x y a)
        (and_congr (apply_change p g r s x y b) (subtract_change p g a b z))))

theorem reciprocal_change (x y : X) : Reciprocal K e o x y ↔ Reciprocal L e o x y :=
  apply_change p g r s x y e

theorem calculation_change (h : Calculates L e f o A) : Calculates K e f o A := by
  obtain ⟨add,sub,mul,pow,both,either,inv⟩ := h
  exact ⟨fun x y z => (add x y z).trans (shift_change p g x y z).symm,
    fun x y z => (sub x y z).trans (subtract_change p g x y z).symm,
    fun x y z => (mul x y z).trans (apply_change p g r s x y z).symm,
    fun x n z => (pow x n z).trans (raise_change p g r s x n z).symm,
    fun x y z => (both x y z).trans (conjunction_change p g r s x y z).symm,
    fun x y z => (either x y z).trans (disjunction_change p g r s x y z).symm,
    fun x y => (inv x y).trans (reciprocal_change p g r s x y).symm⟩

theorem operations_change (h : Operations L e f o) : Operations K e f o :=
  ⟨fun x y z => (shift_change p g x y z).trans ((h.plus x y z).trans (g.plus e x y z).symm),
   fun x y z => (subtract_change p g x y z).trans ((h.minus x y z).trans (g.minus e x y z).symm),
   fun x y z => (apply_change p g r s x y z).trans ((h.times x y z).trans (g.times e x y z).symm),
   fun x n z => (raise_change p g r s x n z).trans ((h.powers x n z).trans (g.exponent e x n z).symm),
   fun x y z => (conjunction_change p g r s x y z).trans ((h.both x y z).trans (g.both e x y z).symm),
   fun x y z => (disjunction_change p g r s x y z).trans ((h.either x y z).trans (g.either e x y z).symm),
   fun x y => (reciprocal_change p g r s x y).trans ((h.inverse x y).trans (g.inverse e x y).symm)⟩

#print axioms step_mark_change
#print axioms subtract_change
#print axioms raise_change
#print axioms bit_change
#print axioms conjunction_change
#print axioms disjunction_change
#print axioms reciprocal_change
#print axioms calculation_change
#print axioms operations_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
