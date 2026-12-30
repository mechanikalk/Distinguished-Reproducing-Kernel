import RHSelfProjection
import RHSelfReflection
import RHSelfFour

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


/-- All tests are recovered on the same pair, without recording
    any of the hypotheses as a substitute for recovering them. -/
theorem self_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L (((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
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
  have all := self_criterion.mp ⟨loop,K,L,s⟩
  have rest := And.intro all.1 all.2.2
  have back := (self_restored all).1
  obtain ⟨consistent,point,hit,_,_,rot,fe,check⟩ := all
  have cycle := (self_cycle consistent point hit rot fe check).1
  have project := self_project (contact_directions s loop)
  exact (hs_member_rule s _).mp ⟨rest,self_contact_iff.mpr (fun x k _ => project k x),
    point,back,project,cycle,local_kernels s loop⟩

/-- Start at the contact equation. All the obligations, cycle and both
    evaluations are members. In reverse only the saved equation is read. -/
theorem self_record_iff (rest : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ↔
    ∃ K L, rax_solution Q e K L ∧ hs_member K L (((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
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
  · intro equal
    obtain ⟨loop,K,L,s⟩ := (self_projection_iff rest).mpr equal
    exact ⟨K,L,s,self_record s loop⟩
  rintro ⟨_,_,_,stored⟩
  exact (hs_member_read stored).2.1

/-- The self-contacting presentation of the constructed solution
    records every condition and the earlier named input together. -/
theorem self_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧
      (((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
      (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
      (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) ∧
      ∀ Z : Prop, (Concise.ContactInput.datum Q → Z) → hs_member K L Z) := by
  obtain ⟨X,Q,e,K,L,s,pin⟩ := hs_direct_entry
  obtain ⟨t,p,_⟩ := hs_exact_decode s pin (Links L) (.inr (fun _ _ => Iff.rfl))
  have old := hs_exact_criterion.mpr ⟨e,K,L,t,p⟩
  have saved := self_record t (hs_face_order s).2
  exact ⟨X,Links L,e,K,L,t,(hs_member_rule t _).mp
    ⟨old,hs_member_read saved,fun Z derive => (hs_member_rule t Z).mp (derive old)⟩⟩

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

/-- A specific successful comparison loses its answer when restricted
    to the second point's own direction. The other tests still pass. -/
theorem self_lost_contact :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∃ k, Q e k ∧ ¬ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k e a ∧ Q a k) ∧
    ¬ (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) := by
  obtain ⟨equal,back,hit,rest,_,_,_⟩ := self_split_boundary
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  obtain ⟨x,xe,miss⟩ := Split.isotropic i sq
  have ex := Split.symmetric _ _ xe
  have lost : ¬ ∃ a, Contact.A Split.bilinear x a ∧
      Contact.Agree Split.bilinear x pe a ∧ Split.bilinear a x :=
    fun ⟨a,xa,_,ax⟩ => miss a (frame_direction.mp xa) (Split.symmetric _ _ ax)
  exact ⟨⟨equal,hit,rest⟩,back,⟨x,ex,lost⟩,fun h => lost ((h pe x).mp ex)⟩

#print axioms self_record
#print axioms self_record_iff
#print axioms self_exists
#print axioms self_lost_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
