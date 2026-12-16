import NativeJointBooleanChecker

/-! Exact acceptance correspondence with the unchanged derivation-producing
checker. This is a theorem about the evaluators, not an additional proof rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointBooleanChecker
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference Derivation)

theorem bind_isSome (x : Option α) (f : α → Option β) :
    (x.bind f).isSome = provided x (fun a => (f a).isSome) := by cases x <;> rfl

theorem provided_const (x : Option α) (b : Bool) :
    provided x (fun _ => b) = (x.isSome && b) := by cases x <;> rfl

theorem and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem castProof_isSome (inferRule : RuleInference RuleCode)
    (p q : TypedFormula Γ) (d : Derivation inferRule Γ Δ q) :
    (NativeJointExtensible.castProof inferRule p q d).isSome = decide (q = p) := by
  unfold NativeJointExtensible.castProof
  split <;> simp_all

theorem lookupHyp_formula (inferRule : RuleInference RuleCode) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (n : Nat) :
    (NativeJointExtensible.lookupHyp inferRule Γ Δ n).map Sigma.fst = lookupFormula Δ n := by
  induction Δ generalizing n with
  | nil => rfl
  | cons p Δ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [NativeJointExtensible.lookupHyp, lookupFormula]
      cases hd : NativeJointExtensible.lookupHyp inferRule Γ Δ n with
      | none => simpa only [hd] using ih n
      | some d => simpa only [hd] using ih n

theorem dependent_isSome {value : Option α}
    {next : (a : α) → value = some a → Option β} {result : α → Bool}
    (h : ∀ a ha, (next a ha).isSome = result a) :
    (match hv : value with | none => none | some a => next a hv).isSome = provided value result := by
  cases value with
  | none => rfl
  | some a => exact h a rfl

set_option linter.unusedSimpArgs false in
theorem checkTyped_eq_old (inferRule : RuleInference RuleCode)
    (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) (proof : Proof RuleCode) :
    (NativeJointExtensible.checkTyped inferRule Γ Δ p proof).isSome =
      checkTyped inferRule Γ Δ p proof := by
  induction proof generalizing Γ with
  | rule code =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    exact dependent_isSome (value := inferRule Γ Δ code)
      (fun q hq => castProof_isSome (Δ := Δ) inferRule p q (.rule code hq))
  | hyp n =>
    have hh := lookupHyp_formula inferRule Γ Δ n
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    cases hd : NativeJointExtensible.lookupHyp inferRule Γ Δ n with
    | none => simp only [hd, Option.map_none] at hh; simp [← hh, provided]
    | some d =>
      rcases d with ⟨q,d⟩
      simp only [hd, Option.map_some] at hh
      simp [← hh, provided, castProof_isSome]
  | truth => exact castProof_isSome inferRule p .truth .truth
  | absurd d ih => simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | conjIntro dp dq ihp ihq =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ihp, ihq]
  | conjLeft other d ih =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | conjRight other d ih =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | impIntro d ih =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | impElim premise di dp ihi ihp =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ihi, ihp]
  | allIntro d ih =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | allElim a body argument d ih =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, castProof_isSome, ih]
  | exIntro argument d ih =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | exElim a body de db ihe ihb =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ihe, ihb]
  | eqRefl =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, castProof_isSome]
  | eqSymm d ih =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ih]
  | eqTrans middle ds dt ihs iht =>
    cases p <;> simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, ihs, iht]
  | eqSubst a body left right de dp ihe ihp =>
    simp [NativeJointExtensible.checkTyped, checkTyped, bind_isSome, provided_const, castProof_isSome, ihe, ihp, and_assoc]
  | beta =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    split <;> simp_all [castProof_isSome]
  | fstPair =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    split <;> simp_all [castProof_isSome]
  | sndPair =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    split <;> simp_all [castProof_isSome]
  | prodExt ds dt ihs iht =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    split <;> simp_all [bind_isSome, provided_const]
  | funExt d ih =>
    simp only [NativeJointExtensible.checkTyped, checkTyped]
    split <;> simp_all [bind_isSome, provided_const]

theorem check_eq_old (inferRule : RuleInference RuleCode) (proof : Proof RuleCode) (formula : Formula) :
    check inferRule proof formula = NativeJointExtensible.check inferRule proof formula := by
  unfold check NativeJointExtensible.check
  cases he : elaborateFormula [] formula with
  | none => rfl
  | some p => exact (checkTyped_eq_old inferRule [] [] p proof).symm

end Concise.NativeJointBooleanChecker
