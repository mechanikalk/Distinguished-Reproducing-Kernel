import Construction
import Fold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- Existence and verification use the same two tables and the same unit. -/
theorem hs_shared_model :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      Concise.ContactInput.datum R ∧ pure_record U (pure_record V (hs_shared R i U V)) ∧
      ∀ T, pure_chain U V (hs_shared R i U V) T → VerifiedBit U T ∧ VerifiedBit V T := by
  obtain ⟨Y,R,i,U,V,s,pin⟩ := hs_direct_entry
  exact ⟨Y,R,i,U,V,hs_exact_criterion.mpr ⟨i,U,V,s,pin⟩,hs_shared_record s pin⟩

/-- A single unconditional witness. It carries the datum, the common
    result, the full recording equivalence and its own recovery theorem. -/
theorem hs_fold_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      hs_member K L (Concise.ContactInput.datum Q) ∧
      hs_member K L (hs_shared Q e K L ∧ (∀ Z, Z ↔ hs_member K L Z)) ∧
      hs_member K L (Concise.ContactInput.datum Q ↔
        ∃ i U V, hs_member U V (hs_shared Q i U V ∧ (∀ Z, Z ↔ hs_member U V Z))) ∧
      ∀ Z, Z ↔ hs_member K L Z := by
  obtain ⟨X,Q,e,K,L,s,pin⟩ := hs_direct_entry
  have rule := hs_member_rule s
  exact ⟨X,Q,e,K,L,(rule _).mp (hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩),
    (rule _).mp ⟨hs_at_pair s pin,rule⟩,(rule _).mp hs_fold_iff,rule⟩

#print axioms hs_fold_exists
#print axioms hs_shared_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
