import RHPolarSelection
import RHResidualRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

/-- The same local test as polar_select. All scalar data, the two tables,
    the existence of a turn and a trace zero, and the two line tests
    occur in the conclusion. Both orientations are covered. -/
theorem residual_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      (∀ s c z, Casimir Q e o s c → IntrinsicSum Q c e z →
        (Critical Q e o s ↔ ∀ y, ro_positive Q e o y →
          ∃ a m p b h i l, ro_positive Q e o a ∧ ro_positive Q e o m ∧
            am_mul Q e o z m p ∧ IntrinsicSum Q a p b ∧ NormAt Q e o b h ∧
            am_mul Q e o a m i ∧ am_mul Q e o i y l ∧ ro_less Q e o h l)) ∧
      (∀ n s, Boundary Q e o n s →
        Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
      ∀ i, Turn Q e o i →
        let S := Gaussian Q e o i
        (∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n) ∧
        (∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
          ∃ s c z d, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
            IntrinsicSum Q e z d ∧ IntrinsicSum Q n d o ∧
            PathTrace Q e o S K L z p o ∧ TraceApproach Q e o S K L s ∧
            Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
        (∀ s c z p t, Casimir Q e o s c → IntrinsicSum Q c e z →
          PathTrace Q e o S K L z p t → SameRow Q t o →
          Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
        (∀ s, Aligned Q e s → TraceApproach Q e o S K L s → Critical Q e o s)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices proved : result from ⟨proved,(hs_member_rule sol _).mp proved⟩
  refine ⟨turn_exists w,fun _ _ _ => residual_criterion w,fun _ _ => residual_boundary w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨p,n,ei,ee,pn,atom⟩ := first_atom w hi
  exact ⟨⟨p,n,ei,ee,(prime_iff_atom w hi).mpr atom,pn⟩,
    fun _ _ => residual_prime_root w hi eq k' l',
    fun _ _ _ _ _ => residual_trace w hi eq k' l',
    fun _ => residual_closed w hi eq k' l'⟩

/-- A closed witness with a genuine norm-two prime and a finite trace
    zero on the selected pair, independent of an external scalar field. -/
theorem residual_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop)
      (p n s c z : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p n ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      PathTrace Q e o (Gaussian Q e o i) K L z p o ∧
      TraceApproach Q e o (Gaussian Q e o i) K L s ∧
      Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,pair,⟨⟨i,hi⟩,_,_,all⟩,_⟩ := (residual_return (polar_recover sol ee)).2 e ee
  obtain ⟨⟨p,n,ei,two,hp,pn⟩,roots,_⟩ := all i hi
  obtain ⟨s,c,z,_,cs,shift,_,_,path,near,rest⟩ := roots p n hp pn
  exact ⟨X,Q,e,o,i,K,L,p,n,s,c,z,ee,zero,pair,hi,ei,two,hp,pn,cs,shift,path,near,rest⟩

#print axioms residual_return
#print axioms residual_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
