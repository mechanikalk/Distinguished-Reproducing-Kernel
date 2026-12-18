import RHSpinBoundary
import RHLiftClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Store the local tests, reconstructed perpendicular motion, scalar
    cycle and kernel equations as propositions of the same solution. -/
theorem spin_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ∧
      (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
      (∃ f, hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e ∧
    (∀ x, ∃ y z u, TurnAt Q f e x y ∧ TurnAt Q f e y z ∧
      TurnAt Q f e z u ∧ TurnAt Q f e u x) ∧
    (∀ x y u v, TurnAt Q f e x u → TurnAt Q f e y v → Contact.Match Q u v y x)) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  have share := spin_recognition.mp ⟨loop,K,L,s⟩
  have h := spin_criterion.mp ⟨loop,K,L,s⟩
  have motion := spin_reproduction ⟨h.1,loop,h.2.2.2⟩
  obtain ⟨_,_,_,turn,kernels⟩ := hs_member_read (lift_record s loop)
  exact (hs_member_rule s _).mp ⟨share,h.2.2.1,motion,turn,kernels⟩

/-- The tests are sufficient to obtain a solution recording them and
    the recovered results. The converse reads the tests back. -/
theorem spin_record_iff :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ↔
    ∃ K L, rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ∧
      (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
      (∃ f, hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e ∧
    (∀ x, ∃ y z u, TurnAt Q f e x y ∧ TurnAt Q f e y z ∧
      TurnAt Q f e z u ∧ TurnAt Q f e u x) ∧
    (∀ x y u v, TurnAt Q f e x u → TurnAt Q f e y v → Contact.Match Q u v y x)) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  constructor
  · intro h
    obtain ⟨loop,K,L,s⟩ := spin_recognition.mpr h
    exact ⟨K,L,s,spin_record s loop⟩
  rintro ⟨_,_,_,record⟩
  exact (hs_member_read record).1

/-- An instance with no input table or supplied field. -/
theorem spin_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ∧
      (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
      (∃ f, hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e ∧
    (∀ x, ∃ y z u, TurnAt Q f e x y ∧ TurnAt Q f e y z ∧
      TurnAt Q f e z u ∧ TurnAt Q f e u x) ∧
    (∀ x y u v, TurnAt Q f e x u → TurnAt Q f e y v → Contact.Match Q u v y x)) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  obtain ⟨X,Q,e,K,L,s,pin⟩ := hs_direct_entry
  obtain ⟨t,_,_⟩ := hs_exact_decode s pin (Links L) (.inr (fun _ _ => Iff.rfl))
  exact ⟨X,Links L,e,K,L,t,spin_record t (hs_face_order s).2⟩

#print axioms spin_record
#print axioms spin_record_iff
#print axioms spin_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
