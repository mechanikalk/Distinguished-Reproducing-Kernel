import NativeCompletedReflectionMeaning
import NativeCompletedGuardedEquality

/-! Unrestricted original scalar reflection soundness in the constructed Cauchy quotient field. True guards are extracted from the existing typed context; no
new inference rule, empty-guard or polynomial-safe condition is introduced. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedGuardedReflection
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore
universe u
variable {Scalar Index : Type u} {ops : ScalarOps Scalar}

open NativeScalarReflectionMeaning

open NativeCompletedReflectionMeaning

variable {Idx : Type}
local notation "O" => NativeCompletedReflectionMeaning.operatorOps NativeCompletedScalarAlgebra.inverse

theorem guardTerm_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) (a : ArithmeticTerm)
    (h : guardTerm atoms p = some a) (hp : evalFormula ops p ρ) :
    scalarEval ops (valuation ops ρ atoms) a ≠ ops.zero := by
  unfold guardTerm at h
  split at h
  next t =>
    intro hz
    have ht : evalTerm ops t ρ = ops.zero := (reify_sound ops ρ atoms t a h).symm.trans hz
    exact hp ht
  next => cases h

theorem inferTyped_sound (ρ : Env (NativeCauchyScalars.CompletedScalar) Idx Γ)
    (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) (p : TypedFormula Γ)
    (h : inferTyped atoms Δ equationIndices guardIndices proof s t = some p)
    (hΔ : NativeJointDerivation.ContextHolds O ρ Δ) : evalFormula O p ρ := by
  cases ha : reify atoms s with
  | none => simp [inferTyped, ha] at h
  | some a =>
    cases hb : reify atoms t with
    | none => simp [inferTyped, ha, hb] at h
    | some b =>
      cases he : selected (equation atoms) Δ equationIndices with
      | none => simp [inferTyped, ha, hb, he] at h
      | some equations =>
        cases hg : selected (guardTerm atoms) Δ guardIndices with
        | none => simp [inferTyped, ha, hb, he, hg] at h
        | some guards =>
          simp only [inferTyped, ha, hb, he, hg] at h
          change (if NativeEqualityCore.check guards equations proof a b then
            some (TypedFormula.eq s t) else none) = some p at h
          split at h
          next hc =>
            cases Option.some.inj h
            have heq := selected_sound ρ (equation atoms) _ (equation_sound O ρ atoms) Δ
                equationIndices equations hΔ he
            have hequations : NativeCompletedGuardedEquality.EqHolds (valuation O ρ atoms) equations := by
              intro e hm
              have he' := heq e hm
              simpa only [NativeCompletedReflectionMeaning.scalarEval_operator] using he'
            have hguard := selected_sound ρ (guardTerm atoms) _ (guardTerm_sound O ρ atoms) Δ
                guardIndices guards hΔ hg
            have hguards : NativeCompletedRationalNormalization.ContextHolds (valuation O ρ atoms) guards := by
              intro g hm
              have hgn := hguard g hm
              simpa only [NativeCompletedReflectionMeaning.scalarEval_operator] using hgn
            have equality := NativeCompletedGuardedEquality.check_sound (valuation O ρ atoms)
              guards equations proof a b hguards hequations hc
            unfold NativeCompletedRationalNormalization.E at equality
            rw [← NativeCompletedReflectionMeaning.scalarEval_operator NativeCompletedScalarAlgebra.inverse _ a, ← NativeCompletedReflectionMeaning.scalarEval_operator NativeCompletedScalarAlgebra.inverse _ b,
              reify_sound O ρ atoms s a ha, reify_sound O ρ atoms t b hb] at equality
            exact equality
          next => cases h

/-- Every payload accepted by the unchanged scalar reflection inference is sound
for this constructed field, including guarded inverses in ideal leaves. -/
theorem rule_sound (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ)
    (h : inferRule Γ Δ code = some p)
    (ρ : Env (NativeCauchyScalars.CompletedScalar) Idx Γ)
    (hΔ : NativeJointDerivation.ContextHolds O ρ Δ) : evalFormula O p ρ := by
  cases ha : atomTerms Γ code.atoms with
  | none => simp [inferRule, ha] at h
  | some atoms =>
    cases hs : scalar Γ code.left with
    | none => simp [inferRule, ha, hs] at h
    | some s =>
      cases ht : scalar Γ code.right with
      | none => simp [inferRule, ha, hs, ht] at h
      | some t =>
        simp only [inferRule, ha, hs, ht] at h
        exact inferTyped_sound ρ atoms Δ code.equationIndices code.guardIndices
          code.proof s t p h hΔ

theorem rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) O inferRule := by
  intro Γ Δ code p h ρ hΔ
  exact rule_sound Γ Δ code p h ρ hΔ

end Concise.NativeCompletedGuardedReflection
