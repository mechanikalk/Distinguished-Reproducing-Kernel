import NativeScalarReflectionMeaning
import NativeCompletedEqualityMeaning

/-! Scalar reflection over the explicit Cauchy quotient carrier.
The generic reification lemmas are reused; all carrier laws are proved concretely. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedReflectionMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore
universe u
variable {Scalar Index : Type u} {ops : ScalarOps Scalar}

open NativeScalarReflectionMeaning

variable {Idx : Type}
variable (inverse : NativeCauchyScalars.CompletedScalar → NativeCauchyScalars.CompletedScalar)

def operatorOps : ScalarOps (NativeCauchyScalars.CompletedScalar) where
  zero := 0
  one := 1
  neg := Neg.neg
  add := HAdd.hAdd
  mul := HMul.hMul
  inv := inverse
  star := NativeCompletedScalarAlgebra.star

theorem scalarEval_operator (ρ : Nat → NativeCauchyScalars.CompletedScalar) (t : NativeGeometryCore.Term) :
    scalarEval (operatorOps inverse) ρ t =
      NativeCompletedPolynomialMeaning.evalTerm inverse ρ t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | neg a ih => exact congrArg Neg.neg ih
  | add a b iha ihb => exact NativeJointOperatorScalarsCore.congrArgTwo HAdd.hAdd iha ihb
  | mul a b iha ihb => exact NativeJointOperatorScalarsCore.congrArgTwo HMul.hMul iha ihb
  | inv a ih => exact congrArg inverse ih
  | conj a ih => exact congrArg (NativeCompletedScalarAlgebra.star) ih

local notation "O" => operatorOps inverse

theorem inferTyped_sound (ρ : Env (NativeCauchyScalars.CompletedScalar) Idx Γ)
    (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) (p : TypedFormula Γ)
    (hsafe : ∀ equations, selected (equation atoms) Δ equationIndices = some equations →
      NativeCompletedEqualityMeaning.PolynomialSafe equations proof)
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
            have hequations : NativeCompletedEqualityMeaning.EqHolds inverse (valuation O ρ atoms) equations := by
              intro e hm
              have he' := heq e hm
              simpa only [scalarEval_operator] using he'
            have equality := NativeCompletedEqualityMeaning.check_sound inverse (valuation O ρ atoms)
              guards equations proof a b hequations (hsafe equations he) hc
            rw [← scalarEval_operator inverse _ a, ← scalarEval_operator inverse _ b,
              reify_sound O ρ atoms s a ha, reify_sound O ρ atoms t b hb] at equality
            exact equality
          next => cases h

/-- A syntactic condition on the actual arithmetic proof after existing reification.
It adds no mathematical axiom or inference rule. -/
def RulePolynomialSafe (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) : Prop :=
  ∀ atoms equations, atomTerms Γ code.atoms = some atoms →
    selected (equation atoms) Δ code.equationIndices = some equations →
    NativeCompletedEqualityMeaning.PolynomialSafe equations code.proof

/-- Soundness of the actual unchanged reflection inference, restricted to the
stated polynomial-safe fragment, in the constructed operator scalar carrier. -/
theorem rule_sound (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ)
    (hsafe : RulePolynomialSafe Γ Δ code) (h : inferRule Γ Δ code = some p)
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
        exact inferTyped_sound inverse ρ atoms Δ code.equationIndices code.guardIndices
          code.proof s t p (fun equations he => hsafe atoms equations ha he) h hΔ

end Concise.NativeCompletedReflectionMeaning
