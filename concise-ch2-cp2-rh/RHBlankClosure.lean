import RHBlankBoundary
import RHSpinClosure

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


/-- Record the restricted tests and the results at the same solution.
    The full comparison, the perpendicular motion and the inverse law
    use the same witness f as the local step. -/
theorem blank_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ∧
      (∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      (∃ f, Q f f ∧ sx_quiet Q f e ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
      (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧ hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e ∧
      (∀ k x y a u v, TestAt Q f e k a → TestAt Q f e x u → TestAt Q f e y v →
      ((Contact.A Q k x ↔ Contact.A Q a u) ∧
       (Contact.Agree Q k x y ↔ Contact.Agree Q a u v))) ∧ (∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x)) ∧
      (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
      (∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))))) := by
  have tests := blank_criterion.mp ⟨loop,K,L,s⟩
  obtain ⟨sym,_,roots,f,ff,eq,share⟩ := tests
  have pre := blank_pre share
  obtain ⟨_,o,z⟩ := blank_start sym loop roots eq pre
  have point := blank_point z share
  have fe := (blank_restore sym loop ff roots eq pre).1
  have full := blank_complete sym loop ff roots eq share
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq pre
  obtain ⟨_,_,_,turn,kernels⟩ := hs_member_read (spin_record s loop)
  exact (hs_member_rule s _).mp ⟨blank_criterion.mp ⟨loop,K,L,s⟩,
    fun _ zero => (blank_switch zero).mp point,point,
    ⟨f,ff,fe,eq,full,rot,across,blank_readings sym loop ff roots eq pre,
      blank_inverse sym loop ff roots eq pre⟩,turn,kernels⟩

/-- A solution recording the input tests is equivalent to those tests.
    The reverse implication just reads the entry. -/
theorem blank_record_iff :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    ∃ K L, rax_solution Q e K L ∧ hs_member K L ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) := by
  constructor
  · intro tests
    obtain ⟨loop,K,L,s⟩ := blank_criterion.mpr tests
    exact ⟨K,L,s,(hs_member_rule s _).mp tests⟩
  rintro ⟨_,_,_,record⟩
  exact hs_member_read record

/-- Closed existence and recording, using the constructed solution. -/
theorem blank_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ∧
      (∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o) ∧
      (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
      (∃ f, Q f f ∧ sx_quiet Q f e ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
      (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧ hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e ∧
      (∀ k x y a u v, TestAt Q f e k a → TestAt Q f e x u → TestAt Q f e y v →
      ((Contact.A Q k x ↔ Contact.A Q a u) ∧
       (Contact.Agree Q k x y ↔ Contact.Agree Q a u v))) ∧ (∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x)) ∧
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
  exact ⟨X,Links L,e,K,L,t,blank_record t (hs_face_order s).2⟩

#print axioms blank_record
#print axioms blank_record_iff
#print axioms blank_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
