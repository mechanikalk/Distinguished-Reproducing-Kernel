import RHCancelPlane
import RHStepJoint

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


theorem cancel_fixed (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k :=
  step_rows_fixed (R:=Q) (fun x k => (point k x).symm)

/-- The point rule and the remaining local tests are displayed separately. -/
theorem cancel_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · intro sol
    exact ⟨self_point (contact_direction_iff.mpr sol),
      cancel_restrict (step_fixed_criterion.mp sol).1⟩
  rintro ⟨point,geo⟩
  exact step_fixed_criterion.mpr ⟨cancel_from_box geo point,cancel_fixed point⟩

/-- On this restricted background the column alone recovers all points. -/
theorem cancel_column_iff (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔ (∀ x, Q x e → ¬ sx_quiet Q x x) := by
  obtain ⟨_,z⟩ := cancel_blank geo
  refine ⟨cancel_diagonal geo.1 z,?_⟩
  intro column
  obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := cancel_expand geo column
  have share := (blank_flow sym).mpr flow
  have eq := (step_restore sym loop ff roots rows ax share).2
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq share
  exact self_point (lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩
    (fun k ke h => column k ke ((spin_quiet sym).mpr h)))

theorem cancel_diagonal_iff (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔ (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) := by
  obtain ⟨_,zero⟩ := cancel_blank geo
  exact ⟨fun point => step_live_diagonal (cancel_from_box geo point) (cancel_fixed point),
    fun diag => (cancel_column_iff geo).mpr (cancel_raw geo.1 zero diag)⟩

/-- Both adjoints, the diagonal weights, the response, the exponent,
    and the two tables are derived together at the same unit. -/
theorem cancel_joint (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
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
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b)) :=
  step_joint (cancel_from_box geo point) (cancel_fixed point)

#print axioms cancel_fixed
#print axioms cancel_criterion
#print axioms cancel_column_iff
#print axioms cancel_diagonal_iff
#print axioms cancel_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
