import RHCancelSelection
import RHCalibrationReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- The point rule holds in both presentations, regardless of the
    sign of the original unit contact. -/
theorem cancel_point (s : rax_solution Q e K L) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have pos := (hs_both_inputs s).2
  have point := (cancel_criterion.mp ⟨(hs_face_order s).2,K,L,pos⟩).1
  obtain ⟨a,b⟩ := calibration_inputs s
  obtain ⟨c,d⟩ := calibration_inputs pos
  intro k x
  have reads (i : X) := (b i x k).trans (d i x k).symm
  have rows : Contact.Row Q x k ↔ Contact.Row (Links L) x k :=
    (Contact.whole Q x k).trans ((Iff.intro
      (fun r i => (reads i).mp (r i)) (fun r i => (reads i).mpr (r i))).trans
      (Contact.whole (Links L) x k).symm)
  exact rows.trans ((point k x).trans
    (and_congr ((c k x).trans (a k x).symm) (reads k).symm))

/-- The unique graphs are computed using (5) and the unit. Read
    them through the positive contact presentation to expose the
    single cubic equation. Equality across units is also characterized. -/
theorem cancel_canonical (h : ∃ K L, rax_solution Q e K L) :
    let C := CalFirst (Contact.Agree Q) e
    let B := CalSecond (Contact.Agree Q) e
    rax_solution Q e C B ∧
    (∀ K L : X → X → X → Prop, rax_solution Q e K L ↔
      (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ i K L, rax_solution Q i K L → (Contact.Row Q e i ↔
      (∀ x y a, C x y a ↔ K x y a) ∧ (∀ x y b, B x y b ↔ L x y b))) ∧
    (let Q := Links B
     let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
       ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
     let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
     (∀ x y a, C x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
    (∀ x y b, B x y b ↔ ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b)))) := by
  intro C B
  obtain ⟨K,L,s⟩ := h
  obtain ⟨first,second⟩ := calibration_return s
    (E:=Contact.Agree Q) (i:=e) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have chosen : rax_solution Q e C B := cancel_graph s first second
  exact ⟨chosen,fun _ _ => ⟨fun r => rax_same_mark r chosen,
      fun g => cancel_graph chosen g.1 g.2⟩,
    fun _ _ _ r => calibration_unique chosen r (fun _ _ _ => Iff.rfl),
    cancel_equation (hs_both_inputs chosen).2 (hs_face_order chosen).2⟩

/-- The historical formal datum suffices, with no extra unit,
    normalization, field or geometric hypotheses in this theorem. -/
theorem cancel_datum (h : Concise.ContactInput.datum Q) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ∃ e, let C := CalFirst (Contact.Agree Q) e
    let B := CalSecond (Contact.Agree Q) e
    rax_solution Q e C B ∧
    (∀ K L : X → X → X → Prop, rax_solution Q e K L ↔
      (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ i K L, rax_solution Q i K L → (Contact.Row Q e i ↔
      (∀ x y a, C x y a ↔ K x y a) ∧ (∀ x y b, B x y b ↔ L x y b))) ∧
    (let Q := Links B
     let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
       ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
     let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
     (∀ x y a, C x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
    (∀ x y b, B x y b ↔ ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b)))) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  exact ⟨cancel_point s,e,cancel_canonical ⟨K,L,s⟩⟩

#print axioms cancel_point
#print axioms cancel_canonical
#print axioms cancel_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
