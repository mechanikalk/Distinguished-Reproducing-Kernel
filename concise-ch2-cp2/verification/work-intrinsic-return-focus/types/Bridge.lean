namespace Concise.Front.Scope
open Drk.Logicality.NativeArithmetic
open ConstructiveScope

/-- The right sides read only the original proposition, never its proof. -/
def legacy : Prop := oldType% Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs
def direct : Prop := oldType% Concise.ConstructiveCompleteness.traceSupported_derivation
def exactOld : Prop := oldType% Concise.ConstructiveCompleteness.traceSupported_complete

theorem legacyCheck : legacy ↔ scOne_complete := by
  constructor
  · intro h φ hc hs ρ ht
    obtain ⟨c,s,t⟩ := (ScopeCompletenessLegacy.input_iff φ ρ).mp ⟨hc,hs,ht⟩
    exact h φ c s ρ t
  intro h φ hc hs ρ ht
  obtain ⟨c,s,t⟩ := (ScopeCompletenessLegacy.input_iff φ ρ).mpr ⟨hc,hs,ht⟩
  exact h φ c s ρ t

theorem directCheck : direct ↔ scOne_complete := by
  constructor
  · intro h φ hc hs
    exact h φ ((recognized φ).mp hs) ((formulaClosed_legacy φ).mp hc)
  intro h φ hs hc
  exact h φ ((formulaClosed_legacy φ).mpr hc) ((recognized φ).mpr hs)

/-- At old inputs the search involution cannot move every point.
    A witness remains a separate issue. -/
theorem nonnull (φ : NFormula)
    (hc : Drk.Logicality.NativeArithmetic.formulaRegisters φ = ∅)
    (hs : TraceSupported φ) (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    let U := scOne_turn (scOne_bit φ)
    (¬ ∀ x, U x ≠ x) ∧ ∀ x y, U x = x → U y = y → x = y := by
  intro U
  exact ⟨scOne_nonnull φ ((formulaClosed_legacy φ).mpr hc) ((recognized φ).mpr hs) ρ ht,
    fun _ _ => scOne_unique_fixed _⟩

/-- All five old statement types are equivalent to the same restricted
    fixed-point assertion for the executable proof-code search. -/
theorem exactFive :
    (legacy ↔ scOne_return) ∧ (direct ↔ scOne_return) ∧
    (exactOld ↔ scOne_return) ∧ (scOne_complete ↔ scOne_return) ∧
    (scOne_derivation ↔ scOne_return) :=
  ⟨legacyCheck.trans scOne_return_exact, directCheck.trans scOne_return_exact,
    legacyCheck.trans scOne_return_exact,scOne_return_exact,scOne_derivation_return⟩

/-- A common canonical proof selector is equivalent to all five. -/
theorem selector :
    (legacy ∧ direct ∧ exactOld ∧ scOne_complete ∧ scOne_derivation) ↔
      Nonempty scOne_selector := by
  refine Iff.trans ?_ scOne_data.symm
  refine Iff.trans ?_ scOne_exact
  exact ⟨fun h => h.2.2.2.1,fun h => ⟨legacyCheck.mpr h,directCheck.mpr h,
    legacyCheck.mpr h,h,scOne_agree.mpr h⟩⟩

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint

theorem records (X : Type) (K : X → X → X → Prop) (w : WholeComparison K) (n : Nat) :
    fold_record K n (legacy ↔ scOne_return) ∧ fold_record K n (direct ↔ scOne_return) ∧
    fold_record K n (exactOld ↔ scOne_return) ∧ fold_record K n (scOne_complete ↔ scOne_return) ∧
    fold_record K n (scOne_derivation ↔ scOne_return) :=
  ⟨contact_register _ exactFive.1 X K w n,contact_register _ exactFive.2.1 X K w n,
   contact_register _ exactFive.2.2.1 X K w n,contact_register _ exactFive.2.2.2.1 X K w n,
   contact_register _ exactFive.2.2.2.2 X K w n⟩

end Concise.Front.Scope
