import NativeJointExtensibleChecker

/-! Small context-sensitive fixture rules exercise nested inference. They are
logical truth/hypothesis rules only; no scalar or geometric law is supplied. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointExtensibleChecks
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointDerivation (ContextHolds)
open NativeJointExtensible

def hypothesisAt : (Δ : List (TypedFormula Γ)) → Nat → Option (TypedFormula Γ)
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: Δ, n + 1 => hypothesisAt Δ n

def fixtureRules : RuleInference Nat := fun _ Δ code =>
  match code with
  | 0 => some .truth
  | n + 1 => hypothesisAt Δ n

theorem hypothesisAt_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (Δ : List (TypedFormula Γ)) (n : Nat) (p : TypedFormula Γ)
    (he : hypothesisAt Δ n = some p) (h : ContextHolds ops ρ Δ) :
    evalFormula ops p ρ := by
  induction Δ generalizing n with
  | nil => cases he
  | cons q Δ ih =>
    cases n with
    | zero => cases he; exact h.1
    | succ n => exact ih n he h.2

theorem fixtureRules_sound (ops : ScalarOps Scalar) :
    RuleSound (Index := Index) ops fixtureRules := by
  intro Γ Δ code p hi ρ h
  cases code with
  | zero => cases hi; exact True.intro
  | succ n => exact hypothesisAt_sound ops ρ Δ n p hi h

theorem accepts_rule_truth : check fixtureRules (.rule 0) .truth = true := by decide

theorem rejects_mismatched_rule : check fixtureRules (.rule 0) .falsity = false := by decide

theorem rejects_missing_rule_hypothesis : check fixtureRules (.rule 1) .truth = false := by decide

theorem nested_rule_uses_shifted_context :
    check fixtureRules (.allIntro (.impIntro (.allIntro (.rule 1))))
      (.all .scalar (.imp (.eq (.bound 0) .zero)
        (.all .scalar (.eq (.bound 1) .zero)))) = true := by decide

theorem nested_rule_rejects_captured_context :
    check fixtureRules (.allIntro (.impIntro (.allIntro (.rule 1))))
      (.all .scalar (.imp (.eq (.bound 0) .zero)
        (.all .scalar (.eq (.bound 0) .zero)))) = false := by decide

theorem rejects_escaping_existential_rule :
    check fixtureRules
      (.impIntro (.exElim .scalar (.eq (.bound 0) .zero) (.rule 1) (.allIntro (.rule 1))))
      (.imp (.ex .scalar (.eq (.bound 0) .zero))
        (.all .scalar (.eq (.bound 0) .zero))) = false := by decide

theorem nested_rule_can_discharge_implication :
    check fixtureRules (.impIntro (.rule 1)) (.imp .falsity .falsity) = true := by decide

theorem accepts_beta_under_binder : check fixtureRules .beta
    (.eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero)
      (.lam .scalar .zero)) = true := by decide

theorem rejects_captured_beta : check fixtureRules .beta
    (.eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero)
      (.lam .scalar (.bound 0))) = false := by decide

theorem fixture_checked_sound (ops : ScalarOps Scalar) (proof : Proof Nat) (f : Formula)
    (h : check fixtureRules proof f = true) : RawHolds (Index := Index) ops .nil f :=
  check_sound ops (fixtureRules_sound ops) proof f h

/-- Inference alone is not a semantic truth oracle: an unsound supplied rule
system can accept falsity but cannot meet the required RuleSound contract. -/
def unsoundRules : RuleInference Unit := fun _ _ _ => some .falsity

theorem unsound_rules_accept : check unsoundRules (.rule ()) .falsity = true := by decide

theorem unsound_rules_have_no_soundness (ops : ScalarOps Scalar) :
    ¬ RuleSound (Index := Index) ops unsoundRules := by
  intro h
  exact h [] [] () .falsity rfl .nil True.intro

end Concise.NativeJointExtensibleChecks
