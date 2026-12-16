import NativeReplayAgreement

/-! Recover the image of the completed axis before assuming it spans.
These are the graph arguments of NativePolarAxis with the spanning
obligation deferred to a separate incidence proof. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Plus Times Conjugate)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalars (Sequence ofSequence sequenceAdd sequenceMul sequenceStar)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
  {a b : Scalar} {x y : X}

structure PartialAxis (Q : X → X → Prop) (e f : X) (s : Scalar → X) : Prop where
  zero : Origin Q (s 0)
  one : s 1=e
  add : ∀ a b, Plus Q e f (s a) (s b) (s (a+b))
  mul : ∀ a b, Times Q e f (s a) (s b) (s (a*b))
  conjugate : ∀ a, Conjugate Q e f (s a) (s (star a))

namespace Finishes
variable (h : Finishes Q e f i) (d : FiniteDrawings Q e f i) (rtest : RapidTests Q e f i)
include h

theorem stream {a : Sequence} {u : Nat → X} (hs : Stream Q e f i a u) :
    ∃ x, Approaches Q e f i u x := by
  obtain ⟨x,hx⟩ := h (drawings_iff.mpr ⟨_,hs⟩)
  exact ⟨x,tends_iff.mp hx⟩

include d

theorem named_total (a : Scalar) : ∃ x, Named Q e f i a x := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep a
  let u n := Classical.choose (d.total (t.values n))
  have hu : Stream Q e f i t u := fun _ => Classical.choose_spec (d.total _)
  obtain ⟨z,hz⟩ := Finishes.stream h hu
  exact ⟨z,t,u,rfl,hu,hz⟩

include rtest

theorem plus_named (hx : Named Q e f i a x) (hy : Named Q e f i b y) :
    ∃ z, Named Q e f i (a+b) z ∧ Plus Q e f x y z := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  obtain ⟨s,v,rfl,hv⟩ := hy
  have hm n := d.plus (hu.1 n) (hv.1 n)
  let w n := Classical.choose (hm n)
  have hp (n) : Plus Q e f (u n) (v n) (w n) := Classical.choose_spec (hm n)
  have hw : Stream Q e f i (sequenceAdd r s) w :=
    fun n => (hu.1 n).add (hv.1 n) (hp n)
  obtain ⟨z,hz⟩ := Finishes.stream h hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,RapidGraph.preserved rtest.plus hu.drawsTo hv.drawsTo (Arrives.drawsTo ⟨hw,hz⟩) hp⟩

theorem times_named (hx : Named Q e f i a x) (hy : Named Q e f i b y) :
    ∃ z, Named Q e f i (a*b) z ∧ Times Q e f x y z := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  obtain ⟨s,v,rfl,hv⟩ := hy
  have hm n := d.times (hu.1 n) (hv.1 n)
  let w n := Classical.choose (hm n)
  have hp (n) : Times Q e f (u n) (v n) (w n) := Classical.choose_spec (hm n)
  have hw : Stream Q e f i (sequenceMul r s) w :=
    fun n => (hu.1 n).mul (hv.1 n) (hp n)
  obtain ⟨z,hz⟩ := Finishes.stream h hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,RapidGraph.preserved rtest.times hu.drawsTo hv.drawsTo (Arrives.drawsTo ⟨hw,hz⟩) hp⟩

theorem conjugate_named (hx : Named Q e f i a x) :
    ∃ y, Named Q e f i (star a) y ∧ Conjugate Q e f x y := by
  obtain ⟨r,u,rfl,hu⟩ := hx
  have hm n := d.conjugate (hu.1 n)
  let w n := Classical.choose (hm n)
  have hw : Stream Q e f i (sequenceStar r) w := fun n => (Classical.choose_spec (hm n)).1
  obtain ⟨z,hz⟩ := Finishes.stream h hw
  exact ⟨z,⟨_,_,rfl,hw,hz⟩,rtest.star hu.drawsTo (Arrives.drawsTo ⟨hw,hz⟩) (fun n => (Classical.choose_spec (hm n)).2)⟩

theorem partial_axis (coh : Coherent Q e f i) :
    ∃ s, PartialAxis Q e f s ∧ ∀ a x, Named Q e f i a x ↔ x=s a := by
  let s a := Classical.choose (Finishes.named_total h d a)
  have hs (a) : Named Q e f i a (s a) := Classical.choose_spec (Finishes.named_total h d a)
  have eq (a x) : Named Q e f i a x ↔ x=s a :=
    ⟨fun hx => coh hx (hs a),fun he => he.symm ▸ hs a⟩
  refine ⟨s,⟨?_,coh (hs 1) Written.one.named,?_,?_,?_⟩,eq⟩
  · obtain ⟨o,ho⟩ := d.origin
    rw [coh (hs 0) (Written.zero ho).named]
    exact ho
  · intro a b
    obtain ⟨z,hz,hp⟩ := Finishes.plus_named h d rtest (hs a) (hs b)
    exact (eq _ _).mp hz ▸ hp
  · intro a b
    obtain ⟨z,hz,hp⟩ := Finishes.times_named h d rtest (hs a) (hs b)
    exact (eq _ _).mp hz ▸ hp
  · intro a
    obtain ⟨y,hy,hc⟩ := Finishes.conjugate_named h d rtest (hs a)
    exact (eq _ _).mp hy ▸ hc

end Finishes

def HasPartialAxis (Q : X → X → Prop) (e f i : X) :=
  ∃ s, PartialAxis Q e f s ∧ ∀ a x, Named Q e f i a x ↔ x=s a

#print axioms Finishes.partial_axis
end Concise.NativeIncidenceDiagram
