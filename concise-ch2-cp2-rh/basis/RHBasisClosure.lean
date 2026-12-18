import RHBasisAlgebra
import RHBasisRecurrence
import RHSharedClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- One object, one origin, the same coefficients and the same
    unit throughout. The partner is reconstructed from K. -/
theorem basis_recover (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o f, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o K (hs_dual K) ∧
        ∀ Z, Z ↔ hs_member K (hs_dual K) Z) := by
  have sol : rax_solution Q e K (hs_dual K) :=
    hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have obj : ZonalObject Q e o f K :=
    ⟨hs_at_pair sol pin,ra_origin w,zonal_restart sol pin w k' l',zonal_orbit w pin k' l',
      zonal_geometry w pin,zonal_bands w pin k' l'⟩
  exact ⟨o,f,(hs_member_rule sol _).mp
    ⟨obj,basis_recurrence w pin,basis_algebra w pin k' l',hs_member_rule sol⟩⟩

/-- The point comparisons suffice, with no input of a scalar system,
    coefficient, interval ordering, spectral parameter or product rule. -/
theorem basis_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) :
    let K := PathCompact Q e
    rax_solution Q e K (PathPartner Q e) ∧
    (∀ x y z, PathPartner Q e x y z ↔ hs_dual K x y z) ∧
    ∃ o f, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o K (hs_dual K) ∧
        ∀ Z, Z ↔ hs_member K (hs_dual K) Z) := by
  intro K
  have sol := (shared_select h).1
  obtain ⟨_,_,_,pin⟩ := shared_mark.mpr h
  exact ⟨sol,fun x y z => ((hs_group_duality sol).1 x y z).symm,basis_recover sol pin⟩

/-- The complete algebra is recorded using the solution's membership
    rule. In the reverse implication the existing object recovers the
    archived datum without using any polynomial conclusions. -/
theorem basis_datum :
    Concise.ContactInput.datum Q ↔ ∃ e o f K, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o K (hs_dual K) ∧
        ∀ Z, Z ↔ hs_member K (hs_dual K) Z) := by
  constructor
  · intro h
    obtain ⟨e,tests⟩ := shared_datum.mp h
    obtain ⟨_,_,o,f,stored⟩ := basis_select tests
    exact ⟨e,o,f,_,stored⟩
  rintro ⟨e,o,f,K,stored⟩
  exact hs_exact_criterion.mpr ⟨e,K,hs_dual K,hs_shared_recover (hs_member_read stored).1.1⟩

theorem basis_exists :
    ∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.datum Q ∧
      ∃ e o f K, hs_member K (hs_dual K)
      (ZonalObject Q e o f K ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o K (hs_dual K) ∧
        ∀ Z, Z ↔ hs_member K (hs_dual K) Z) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  exact ⟨X,Q,h,basis_datum.mp h⟩

#print axioms basis_recover
#print axioms basis_select
#print axioms basis_datum
#print axioms basis_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
