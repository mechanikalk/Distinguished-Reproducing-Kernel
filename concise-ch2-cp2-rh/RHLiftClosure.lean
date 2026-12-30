import RHLiftBoundary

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


/-- Record the reduced conditions and their consequences on the same
    solution. The record is written after the proof of each entry. -/
theorem lift_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  have h := contact_directions s loop
  have all := lift_necessary h
  have proj := self_project h
  obtain ⟨_,_,_,roots,_,f,rot,fe,eq⟩ := all
  have off : ¬ ∀ t, Contact.A Q e t := fun full =>
    rot.2 f e fe e (frame_direction.mp (full f)) loop
  have run := (lift_square h.1 loop off).mpr roots
  have col := (lift_necessary h).2.2.1
  have cycle := (lift_column_cycle h.1 loop run rot fe eq (fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit)).1
  exact (hs_member_rule s _).mp ⟨lift_necessary h,
    self_contact_iff.mpr (fun x k _ => proj k x),proj,cycle,local_kernels s loop⟩

/-- The displayed tests alone characterize existence of such a
    record. Reading the stored tests gives the converse. -/
theorem lift_record_iff :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    ∃ K L, rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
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
    obtain ⟨loop,K,L,s⟩ := lift_criterion.mpr h
    exact ⟨K,L,s,lift_record s loop⟩
  rintro ⟨_,_,_,record⟩
  exact (hs_member_read record).1

/-- A closed instance using the constructed pair in its self-contacting
    presentation. It does not assert that an arbitrary Q passes the tests. -/
theorem lift_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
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
  exact ⟨X,Links L,e,K,L,t,lift_record t (hs_face_order s).2⟩

#print axioms lift_record
#print axioms lift_record_iff
#print axioms lift_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
