import Joint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- A joint record with verified readings at every finite endpoint. -/
def hs_member (K L : X → X → X → Prop) (Z : Prop) : Prop :=
  pure_record K (pure_record L Z) ∧
  ∀ T, pure_chain K L Z T → VerifiedBit K T ∧ VerifiedBit L T

/-- Reading the two records requires no prior hypothesis about the tables. -/
theorem hs_member_read {Z : Prop} (h : hs_member K L Z) : Z :=
  pure_record_read (pure_record_read h.1)

/-- The hypothesis is a proof of the entire proposition, including any
    conditions in it. This rule does not decide arbitrary propositions. -/
theorem hs_member_write (Z : Prop) (p : Z) :
    ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
      rax_solution R i A B → hs_member A B Z := by
  intro Y R i A B s
  exact ⟨(au_both (rax_solution_iff.mp s)).mpr p, hs_exact_register Z p Y R i A B s⟩

/-- Fold the rule for producing and reading arbitrary records back into
    the very same solution. Quantification over Z includes the rule. -/
theorem hs_member_rule (s : rax_solution Q e K L) :
    ∀ Z, Z ↔ hs_member K L Z :=
  fun Z => ⟨fun h => hs_member_write Z h X Q e K L s,hs_member_read⟩

/-- Reverse recovery reads the common geometry alone. The stored rule is
    included to demonstrate closure and is not used as its own proof. -/
theorem hs_fold_iff :
    Concise.ContactInput.datum Q ↔
    ∃ e K L, hs_member K L (hs_shared Q e K L ∧ (∀ Z, Z ↔ hs_member K L Z)) := by
  constructor
  · intro datum
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp datum
    have rule := hs_member_rule s
    exact ⟨e,K,L,(rule _).mp ⟨hs_at_pair s pin,rule⟩⟩
  rintro ⟨e,K,L,stored⟩
  exact hs_exact_criterion.mpr ⟨e,K,L,hs_shared_recover (hs_member_read stored).1⟩

#print axioms hs_member_rule
#print axioms hs_fold_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
