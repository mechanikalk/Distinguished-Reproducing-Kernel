import NativePolarLimits
import NativePolarFinite

/-! Construct all axis labels from finite drawings and their limits.
The completion is over a single radial. No plane coordinates occur in
the hypotheses. Agreement is a result of interleaving. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Plus Times Conjugate)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalars (Sequence ofSequence sequenceAdd sequenceMul sequenceStar)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
  {a b : Scalar} {x y : X}

namespace AxisLimits
variable (h : AxisLimits Q e f i) (d : FiniteDrawings Q e f i)
include h d

theorem named_total (a : Scalar) : ∃ x, Named Q e f i a x := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep a
  let u n := Classical.choose (d.total (t.values n))
  have hu : Stream Q e f i t u := fun _ => Classical.choose_spec (d.total _)
  obtain ⟨z,hz⟩ := h.complete hu
  exact ⟨z,t,u,rfl,hu,hz⟩

theorem plus_named (hx : Named Q e f i a x) (hy : Named Q e f i b y) :
    ∃ z, Named Q e f i (a+b) z ∧ Plus Q e f x y z := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  obtain ⟨s,v,rfl,hv⟩ := hy
  have hm n := d.plus (hu.1 n) (hv.1 n)
  let w n := Classical.choose (hm n)
  have hp (n) : Plus Q e f (u n) (v n) (w n) := Classical.choose_spec (hm n)
  have hw : Stream Q e f i (sequenceAdd r s) w :=
    fun n => (hu.1 n).add (hv.1 n) (hp n)
  obtain ⟨z,hz⟩ := h.complete hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,h.plus hu hv ⟨hw,hz⟩ hp⟩

theorem times_named (hx : Named Q e f i a x) (hy : Named Q e f i b y) :
    ∃ z, Named Q e f i (a*b) z ∧ Times Q e f x y z := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  obtain ⟨s,v,rfl,hv⟩ := hy
  have hm n := d.times (hu.1 n) (hv.1 n)
  let w n := Classical.choose (hm n)
  have hp (n) : Times Q e f (u n) (v n) (w n) := Classical.choose_spec (hm n)
  have hw : Stream Q e f i (sequenceMul r s) w :=
    fun n => (hu.1 n).mul (hv.1 n) (hp n)
  obtain ⟨z,hz⟩ := h.complete hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,h.times hu hv ⟨hw,hz⟩ hp⟩

theorem conjugate_named (hx : Named Q e f i a x) :
    ∃ y, Named Q e f i (star a) y ∧ Conjugate Q e f x y := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  have hm n := d.conjugate (hu.1 n)
  let w n := Classical.choose (hm n)
  have hw : Stream Q e f i (sequenceStar r) w := fun n => (Classical.choose_spec (hm n)).1
  obtain ⟨z,hz⟩ := h.complete hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,h.conjugate hu ⟨hw,hz⟩ (fun n => (Classical.choose_spec (hm n)).2)⟩

theorem axis_data : ∃ s, AxisData Q e f s ∧ ∀ a x, Named Q e f i a x ↔ x=s a := by
  let s a := Classical.choose (h.named_total d a)
  have hs (a) : Named Q e f i a (s a) := Classical.choose_spec (h.named_total d a)
  have eq (a x) : Named Q e f i a x ↔ x=s a :=
    ⟨fun hx => h.named_unique hx (hs a),fun he => he.symm ▸ hs a⟩
  refine ⟨s,⟨?_,h.named_unique (hs 1) Written.one.named,?_,?_,?_,?_⟩,eq⟩
  · obtain ⟨o,ho⟩ := d.origin
    rw [h.named_unique (hs 0) (Written.zero ho).named]
    exact ho
  · intro x hx
    obtain ⟨t,u,hu⟩ := h.dense x hx
    exact ⟨_,((eq (ofSequence t) _).mp ⟨t,u,rfl,hu⟩).symm⟩
  · intro a b
    obtain ⟨z,hz,hp⟩ := h.plus_named d (hs a) (hs b)
    exact (eq _ _).mp hz ▸ hp
  · intro a b
    obtain ⟨z,hz,hp⟩ := h.times_named d (hs a) (hs b)
    exact (eq _ _).mp hz ▸ hp
  · intro a
    obtain ⟨y,hy,hc⟩ := h.conjugate_named d (hs a)
    exact (eq _ _).mp hy ▸ hc

theorem chart (p : Pencils Q e f) (hb : ¬ Box Q) :
    ∃ C : ChartMap Q, C.E=e ∧ C.F=f ∧ C.axisPoint NativeCauchyScalars.imag=i ∧
      ∀ a x, Named Q e f i a x ↔ x=C.axisPoint a := by
  obtain ⟨s,hs,he⟩ := h.axis_data d
  obtain ⟨C,ha,hb',ht⟩ := hs.reconstruct p hb
  refine ⟨C,ha,hb',?_,fun a x => ?_⟩
  · rw [ht]
    exact ((he _ _).mp Written.imag.named).symm
  · rw [ht]
    exact he _ _

end AxisLimits
#print axioms AxisLimits.axis_data
#print axioms AxisLimits.chart
end Concise.NativeIncidenceDiagram
