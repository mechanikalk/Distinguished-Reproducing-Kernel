import NativeJointStructuralEquality
import NativeJointBooleanChecker

/-! The unchanged Boolean proof checker with only its nine large typed-formula
comparisons replaced by structural raw-syntax Boolean comparison. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralChecker
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference)
open NativeJointDerivation (shiftContext)
open NativeJointBooleanChecker (provided lookupFormula)
open NativeJointStructuralEquality (typedFormulaEq)

def checkTyped (inferRule : RuleInference RuleCode) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) : Proof RuleCode → Bool
  | .rule code => provided (inferRule Γ Δ code) fun q => typedFormulaEq (q) (p)
  | .hyp n => provided (lookupFormula Δ n) fun q => typedFormulaEq (q) (p)
  | .truth => typedFormulaEq (TypedFormula.truth) (p)
  | .absurd d => checkTyped inferRule Γ Δ .falsity d
  | .conjIntro dp dq =>
      match p with
      | .conj a b => checkTyped inferRule Γ Δ a dp && checkTyped inferRule Γ Δ b dq
      | _ => false
  | .conjLeft other d => provided (elaborateFormula Γ other) fun q =>
      checkTyped inferRule Γ Δ (.conj p q) d
  | .conjRight other d => provided (elaborateFormula Γ other) fun q =>
      checkTyped inferRule Γ Δ (.conj q p) d
  | .impIntro d =>
      match p with
      | .imp a b => checkTyped inferRule Γ (a :: Δ) b d
      | _ => false
  | .impElim premise di dp => provided (elaborateFormula Γ premise) fun q =>
      checkTyped inferRule Γ Δ (.imp q p) di && checkTyped inferRule Γ Δ q dp
  | .allIntro d =>
      match p with
      | .all a body => checkTyped inferRule (a :: Γ) (shiftContext Δ) body d
      | _ => false
  | .allElim a body argument d => provided (elaborateFormula (a :: Γ) body) fun q =>
      provided (elaborate Γ argument) fun raw => provided (expect a raw) fun t =>
      checkTyped inferRule Γ Δ (.all a q) d && typedFormulaEq (substFormula (single t) q) (p)
  | .exIntro argument d =>
      match p with
      | .ex a body => provided (elaborate Γ argument) fun raw =>
          provided (expect a raw) fun t => checkTyped inferRule Γ Δ (substFormula (single t) body) d
      | _ => false
  | .exElim a body de db => provided (elaborateFormula (a :: Γ) body) fun q =>
      checkTyped inferRule Γ Δ (.ex a q) de &&
        checkTyped inferRule (a :: Γ) (q :: shiftContext Δ) (renameFormula (fun v => .succ v) p) db
  | .eqRefl =>
      match p with
      | .eq s t => typedFormulaEq (TypedFormula.eq s s) (.eq s t)
      | _ => false
  | .eqSymm d =>
      match p with
      | .eq s t => checkTyped inferRule Γ Δ (.eq t s) d
      | _ => false
  | .eqTrans middle ds dt =>
      match p with
      | .eq (a := a) s t => provided (elaborate Γ middle) fun raw => provided (expect a raw) fun m =>
          checkTyped inferRule Γ Δ (.eq s m) ds && checkTyped inferRule Γ Δ (.eq m t) dt
      | _ => false
  | .eqSubst a body left right de dp => provided (elaborateFormula (a :: Γ) body) fun q =>
      provided (elaborate Γ left) fun rawS => provided (expect a rawS) fun s =>
      provided (elaborate Γ right) fun rawT => provided (expect a rawT) fun t =>
      checkTyped inferRule Γ Δ (.eq s t) de &&
        checkTyped inferRule Γ Δ (substFormula (single s) q) dp && typedFormulaEq (substFormula (single t) q) (p)
  | .beta =>
      match p with
      | .eq (.app (.lam body) t) rhs =>
          typedFormulaEq (TypedFormula.eq (.app (.lam body) t) (substTerm (single t) body)) (.eq (.app (.lam body) t) rhs)
      | _ => false
  | .fstPair =>
      match p with
      | .eq (.fst (.pair s t)) rhs => typedFormulaEq (TypedFormula.eq (.fst (.pair s t)) s) (.eq (.fst (.pair s t)) rhs)
      | _ => false
  | .sndPair =>
      match p with
      | .eq (.snd (.pair s t)) rhs => typedFormulaEq (TypedFormula.eq (.snd (.pair s t)) t) (.eq (.snd (.pair s t)) rhs)
      | _ => false
  | .prodExt ds dt =>
      match p with
      | .eq (a := .prod _ _) s t =>
          checkTyped inferRule Γ Δ (.eq (.fst s) (.fst t)) ds &&
            checkTyped inferRule Γ Δ (.eq (.snd s) (.snd t)) dt
      | _ => false
  | .funExt d =>
      match p with
      | .eq (a := .arrow a _) s t =>
          checkTyped inferRule (a :: Γ) (shiftContext Δ)
            (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
              (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) d
      | _ => false

def check (inferRule : RuleInference RuleCode) (proof : Proof RuleCode) (formula : Formula) : Bool :=
  provided (elaborateFormula [] formula) fun p => checkTyped inferRule [] [] p proof


end Concise.NativeJointStructuralChecker
