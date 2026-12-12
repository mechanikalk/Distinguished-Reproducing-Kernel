import NativeJointStructuralChecker

/-! One-step acceptance lemmas for the existing checker. Child checks are explicit
proved equalities, not new proof tags or inference rules. Contexts and targets
are fixed exactly by the original checker's clauses. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralComposition
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference)
open NativeJointStructuralChecker (checkTyped check)
open NativeJointStructuralEquality (typedFormulaEq)

theorem conjIntro (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (dp dq : Proof Code)
    (hp : checkTyped infer Γ Δ p dp = true)
    (hq : checkTyped infer Γ Δ q dq = true) :
    checkTyped infer Γ Δ (.conj p q) (.conjIntro dp dq) = true := by
  change (checkTyped infer Γ Δ p dp && checkTyped infer Γ Δ q dq) = true
  rw [hp, hq]
  rfl

theorem impIntro (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (d : Proof Code)
    (h : checkTyped infer Γ (p :: Δ) q d = true) :
    checkTyped infer Γ Δ (.imp p q) (.impIntro d) = true := h

theorem allIntro (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (p : TypedFormula (a :: Γ)) (d : Proof Code)
    (h : checkTyped infer (a :: Γ) (NativeJointDerivation.shiftContext Δ) p d = true) :
    checkTyped infer Γ Δ (.all a p) (.allIntro d) = true := h

theorem exIntro (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (p : TypedFormula (a :: Γ))
    (argument : Term) (raw : Σ b, TypedTerm Γ b) (t : TypedTerm Γ a) (d : Proof Code)
    (he : elaborate Γ argument = some raw) (ht : expect a raw = some t)
    (hd : checkTyped infer Γ Δ (substFormula (single t) p) d = true) :
    checkTyped infer Γ Δ (.ex a p) (.exIntro argument d) = true := by
  change NativeJointBooleanChecker.provided (elaborate Γ argument) (fun r =>
    NativeJointBooleanChecker.provided (expect a r) (fun v =>
      checkTyped infer Γ Δ (substFormula (single v) p) d)) = true
  rw [he]
  change NativeJointBooleanChecker.provided (expect a raw) (fun v =>
    checkTyped infer Γ Δ (substFormula (single v) p) d) = true
  rw [ht]
  exact hd

theorem exElim (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (body : Formula)
    (q : TypedFormula (a :: Γ)) (p : TypedFormula Γ) (de db : Proof Code)
    (he : elaborateFormula (a :: Γ) body = some q)
    (hde : checkTyped infer Γ Δ (.ex a q) de = true)
    (hdb : checkTyped infer (a :: Γ) (q :: NativeJointDerivation.shiftContext Δ)
      (renameFormula (fun v => .succ v) p) db = true) :
    checkTyped infer Γ Δ p (.exElim a body de db) = true := by
  change NativeJointBooleanChecker.provided (elaborateFormula (a :: Γ) body) (fun r =>
    checkTyped infer Γ Δ (.ex a r) de &&
      checkTyped infer (a :: Γ) (r :: NativeJointDerivation.shiftContext Δ)
        (renameFormula (fun v => .succ v) p) db) = true
  rw [he]
  change (checkTyped infer Γ Δ (.ex a q) de &&
    checkTyped infer (a :: Γ) (q :: NativeJointDerivation.shiftContext Δ)
      (renameFormula (fun v => .succ v) p) db) = true
  rw [hde, hdb]
  rfl

theorem rule (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (code : Code)
    (hi : infer Γ Δ code = some q) (hq : typedFormulaEq q p = true) :
    checkTyped infer Γ Δ p (.rule code) = true := by
  change NativeJointBooleanChecker.provided (infer Γ Δ code) (fun q => typedFormulaEq q p) = true
  rw [hi]
  exact hq

theorem close (infer : RuleInference Code) (formula : Formula)
    (p : TypedFormula []) (proof : Proof Code)
    (he : elaborateFormula [] formula = some p)
    (hd : checkTyped infer [] [] p proof = true) :
    check infer proof formula = true := by
  change NativeJointBooleanChecker.provided (elaborateFormula [] formula)
    (fun q => checkTyped infer [] [] q proof) = true
  rw [he]
  exact hd

end Concise.NativeJointStructuralComposition

#print axioms Concise.NativeJointStructuralComposition.conjIntro
#print axioms Concise.NativeJointStructuralComposition.impIntro
#print axioms Concise.NativeJointStructuralComposition.allIntro
#print axioms Concise.NativeJointStructuralComposition.exIntro
#print axioms Concise.NativeJointStructuralComposition.exElim
#print axioms Concise.NativeJointStructuralComposition.rule
#print axioms Concise.NativeJointStructuralComposition.close
