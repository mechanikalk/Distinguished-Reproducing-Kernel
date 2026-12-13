import NativeDirectionCount
import NativeDirectionPower
import NativeDirectionHalf

/-! The exponent identities, two-sided inverse and logical tables below
only take the untagged reading as input. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}
open Flow (Evaluate Invert)
open Projective (plus times minus exponent both either)

def ScalarAt (A : X → X → X → Prop) (x : X) :=
  ∃ a, Flow.UnitMark A a ∧ Radial (Flow.Contact A) a x

structure Computation (A : X → X → X → Prop) : Prop where
  counting : Counting A
  inverse : ∀ x, ScalarAt A x → (¬ Origin (Flow.Contact A) x ↔
    ∃ y, ScalarAt A y ∧ ¬ Origin (Flow.Contact A) y ∧ Invert A x y ∧ Invert A y x ∧
      (∀ z, Invert A x z ∨ Invert A z x → z=y) ∧
      ∀ b c d, Evaluate A times y b c → Evaluate A times x c d → b=d)
  add_power : ∀ x u v w r s t,
    Evaluate A exponent x u r → Evaluate A exponent x v s → Evaluate A plus u v w →
    (Evaluate A exponent x w t ↔ Evaluate A times r s t)
  mul_power : ∀ x u v w r s, Evaluate A exponent x u r → Count A v →
    Evaluate A times u v w → (Evaluate A exponent x w s ↔ Evaluate A exponent r v s)
  subtract : ∀ x y z, Evaluate A minus x y z ↔ Evaluate A plus y z x
  truth : ∀ o e, Origin (Flow.Contact A) o → Flow.UnitMark A e → ∀ z,
    (Evaluate A both o o z ↔ z=o) ∧
    (Evaluate A both o e z ↔ z=o) ∧
    (Evaluate A both e o z ↔ z=o) ∧
    (Evaluate A both e e z ↔ z=e) ∧
    (Evaluate A either o o z ↔ z=o) ∧
    (Evaluate A either o e z ↔ z=e) ∧
    (Evaluate A either e o z ↔ z=e) ∧
    (Evaluate A either e e z ↔ z=e) ∧
    (Evaluate A minus e o z ↔ z=e) ∧
    (Evaluate A minus e e z ↔ z=o)

theorem Observed.compute (h : Observed A) : Computation A := by
  obtain ⟨e,f,d,_,r,g⟩ := h.solution
  obtain ⟨o,ho⟩ := d.tests.origin
  have p := (d.mobile ho).panel
  have ar := r.arithmetic
  have u := r.decodes.unit
  have scalar (x : X) : ScalarAt A x ↔ Radial (Flow.Contact A) e x :=
    Flow.identify u (fun a => Radial (Flow.Contact A) a x)
  have fresh : NoReturn (Flow.Contact A) e := p.no_return g.clean
  refine ⟨h.counting,?_,?_,?_,fun x y z => (ar.minus x y z).trans (ar.plus y z x).symm,?_⟩
  · intro x rx
    apply (g.laws.inverse x ((scalar x).mp rx)).trans
    exact exists_congr fun y => and_congr (scalar y).symm (and_congr Iff.rfl
      (and_congr (ar.inverse x y).symm (and_congr (ar.inverse y x).symm
      (and_congr (forall_congr' fun z => imp_congr
        (or_congr (ar.inverse x z).symm (ar.inverse z x).symm) Iff.rfl)
        (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
          imp_congr (ar.times _ _ _).symm (imp_congr (ar.times _ _ _).symm Iff.rfl))))))
  · intro x u v w r s t a b add
    exact (ar.powers _ _ _).trans ((power_add_iff p fresh ((ar.powers _ _ _).mp a)
      ((ar.powers _ _ _).mp b) ((ar.plus _ _ _).mp add) t).trans (ar.times _ _ _).symm)
  · intro x u v w b s a c mul
    exact (ar.powers _ _ _).trans ((power_mul_iff p fresh ((ar.powers _ _ _).mp a)
      ((r.count v).mp c) ((ar.times _ _ _).mp mul) s).trans (ar.powers _ _ _).symm)
  · intro z j hz hj w
    obtain rfl := (u j).mp hj
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := g.laws.truth _ hz w
    obtain ⟨a8,a9⟩ := g.laws.complement _ hz w
    exact ⟨(ar.both _ _ _).trans a0,
      (ar.both _ _ _).trans a1,
      (ar.both _ _ _).trans a2,
      (ar.both _ _ _).trans a3,
      (ar.either _ _ _).trans a4,
      (ar.either _ _ _).trans a5,
      (ar.either _ _ _).trans a6,
      (ar.either _ _ _).trans a7,
      (ar.minus _ _ _).trans a8,
      (ar.minus _ _ _).trans a9⟩

#print axioms Observed.compute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
