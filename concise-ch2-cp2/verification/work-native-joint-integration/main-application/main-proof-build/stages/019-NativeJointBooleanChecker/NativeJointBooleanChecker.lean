import NativeJointExtensibleChecker

/-! A Boolean evaluator for every existing extensible logical proof constructor.
It performs the same typed elaboration, binder transport and conclusion checks,
but constructs no Type-valued derivation while evaluating a certificate. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointBooleanChecker
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference Derivation)
open NativeJointDerivation (shiftContext)

def provided (value : Option α) (next : α → Bool) : Bool :=
  match value with
  | none => false
  | some x => next x

def lookupFormula : List (TypedFormula Γ) → Nat → Option (TypedFormula Γ)
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: ps, n + 1 => lookupFormula ps n

def checkTyped (inferRule : RuleInference RuleCode) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) : Proof RuleCode → Bool
  | .rule code => provided (inferRule Γ Δ code) fun q => decide (q = p)
  | .hyp n => provided (lookupFormula Δ n) fun q => decide (q = p)
  | .truth => decide (TypedFormula.truth = p)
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
      checkTyped inferRule Γ Δ (.all a q) d && decide (substFormula (single t) q = p)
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
      | .eq s t => decide (TypedFormula.eq s s = .eq s t)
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
        checkTyped inferRule Γ Δ (substFormula (single s) q) dp && decide (substFormula (single t) q = p)
  | .beta =>
      match p with
      | .eq (.app (.lam body) t) rhs =>
          decide (TypedFormula.eq (.app (.lam body) t) (substTerm (single t) body) = .eq (.app (.lam body) t) rhs)
      | _ => false
  | .fstPair =>
      match p with
      | .eq (.fst (.pair s t)) rhs => decide (TypedFormula.eq (.fst (.pair s t)) s = .eq (.fst (.pair s t)) rhs)
      | _ => false
  | .sndPair =>
      match p with
      | .eq (.snd (.pair s t)) rhs => decide (TypedFormula.eq (.snd (.pair s t)) t = .eq (.snd (.pair s t)) rhs)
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

end Concise.NativeJointBooleanChecker
