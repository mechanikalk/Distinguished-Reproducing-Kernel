import RHStepBoundary
import RHBlankClosure
import RHStepJoint
import RHStepVolume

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


/-- The same solution records the reduced inputs, the recovered full
    tests, the four-cycle and both formulas for the kernel pair. -/
theorem step_record (s : rax_solution Q e K L) (loop : Q e e) :
    hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
      (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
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
  obtain ⟨_,swap,point,facts⟩ := hs_member_read (blank_record s loop)
  exact (hs_member_rule s _).mp ⟨step_criterion.mp ⟨loop,K,L,s⟩,
    (step_fixed_criterion.mp ⟨loop,K,L,s⟩).2,swap,point,facts⟩

/-- At fixed Q and e the return test is equivalent to a solution
    recording that exact test. -/
theorem step_record_iff :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ↔
    ∃ K L, rax_solution Q e K L ∧ hs_member K L ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) := by
  constructor
  · intro tests
    obtain ⟨loop,K,L,s⟩ := step_criterion.mpr tests
    exact ⟨K,L,s,(hs_member_rule s _).mp tests⟩
  rintro ⟨_,_,_,record⟩
  exact hs_member_read record

/-- A constructed example with no proposition parameters. -/
theorem step_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧ hs_member K L (((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
      (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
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
  exact ⟨X,Links L,e,K,L,t,step_record t (hs_face_order s).2⟩

/-- The same result on a constructed contact table. The witnesses
    include the actual weight, the motion and both selected tables. -/
theorem step_joint_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X), Q e e ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    ∃ o f, Origin Q o ∧
    (∃ H i n b, Contact.Paired Q H H ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a)) ∧
    (∃ b c m μ, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      PlaneDet Q e o f (ChartMetric Q e o true e e) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true e e) m ∧
      ro_positive Q e o m ∧ am_mul Q e o m m μ ∧
      (∀ k, (∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q k c) ∧
      ∀ n k, IntrinsicSum Q n e k →
        ((∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q n b)) ∧
    (∀ x, (∃ a m μ, AreaCompact Q e o f x x a ∧ ro_positive Q e o a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o a m e ∧
      am_mul Q e o m m μ ∧ am_mul Q e o a μ m ∧
      ∀ v, am_mul Q e o a v m ↔ SameRow Q v μ) ∧
    (rball Q e o x → ∃ b, AreaPartner Q e o f x x b ∧ ro_positive Q e o b ∧
      PlaneDet Q e o f (ChartMetric Q e o false x x) b ∧
      PlaneDet Q e o f (FirstResponse Q e o false x x) b ∧
      ∀ v, am_mul Q e o b v b ↔ SameRow Q v e)) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, AreaCompact Q e o f x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, AreaPartner Q e o f x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))) ∧
    rax_solution Q e (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
    (∀ K L : X → X → X → Prop, rax_solution Q e K L →
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b)) := by
  obtain ⟨X,Q,e,K,L,s,record⟩ := step_exists
  obtain ⟨tests,fixed,_⟩ := hs_member_read record
  have pair := step_criterion.mpr tests
  have geo := (step_fixed_criterion.mp pair).1
  exact ⟨X,Q,e,pair.1,fixed,step_joint geo fixed⟩

#print axioms step_record
#print axioms step_record_iff
#print axioms step_exists
#print axioms step_joint_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
