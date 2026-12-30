import RHProbeClosure
import RHProbeMetricPairs

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- The selected pair records the symmetric algebraic measurements.
    The input here includes the archived axis naming convention, so
    numerical outputs are unique as point names. -/
theorem probe_measurements (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, ¬ T x y) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y ∧
      ∀ f i j r, (∀ b, Contact.A T k b → ¬ T f b) →
        (∀ b, Contact.A T k b → ¬ T i b) → ReturnedCell T f i j →
        T r k → Contact.Agree T r i j) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    hs_member (PathCompact Q e) (PathPartner Q e)
    (∃ o, Origin Q o ∧ ∀ (sign : Bool) (x y : X),
      (sign = false → rball Q e o x ∧ rball Q e o y) →
    ∃ q t g c s,
      (∀ u v, hs_read Q e o sign e x e y u v ↔ u = q ∧ v = t) ∧
      (∀ u v, hs_read Q e o sign e y e x u v ↔ u = q ∧ v = t) ∧
      IntrinsicSum Q q t e ∧
      (∀ b, hs_sign Q o sign q b ↔ b = g) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b t ↔ b = c) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b g ↔ b = s) ∧
      (s = o ↔ SameRow Q x y) ∧ (t = e ↔ SameRow Q x y) ∧
      (c = o ↔ hs_pair Q e o sign e x e y o)) := by
  have s := (probe_select h).1
  obtain ⟨_,_,_,pin⟩ := probe_marked.mpr h
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (hs_member_rule s _).mp ⟨o,ra_origin w,probe_metric_pairs w pin⟩

#print axioms probe_measurements
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
