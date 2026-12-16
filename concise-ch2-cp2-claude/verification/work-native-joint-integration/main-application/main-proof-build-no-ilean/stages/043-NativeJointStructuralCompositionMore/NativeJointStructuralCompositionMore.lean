import NativeJointStructuralComposition

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralComposition
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference)
open NativeJointStructuralChecker (checkTyped check)
open NativeJointStructuralEquality (typedFormulaEq)
open NativeJointBooleanChecker (provided lookupFormula)

theorem hyp (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (n : Nat)
    (hl : lookupFormula Δ n = some q) (hq : typedFormulaEq q p = true) :
    checkTyped infer Γ Δ p (.hyp n) = true := by
  change provided (lookupFormula Δ n) (fun q => typedFormulaEq q p) = true
  rw [hl]
  exact hq

theorem truth (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ)
    (h : typedFormulaEq .truth p = true) :
    checkTyped infer Γ Δ p .truth = true := h

theorem absurd (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) (d : Proof Code)
    (h : checkTyped infer Γ Δ .falsity d = true) :
    checkTyped infer Γ Δ p (.absurd d) = true := h

theorem conjLeft (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (other : Formula) (d : Proof Code)
    (he : elaborateFormula Γ other = some q)
    (hd : checkTyped infer Γ Δ (.conj p q) d = true) :
    checkTyped infer Γ Δ p (.conjLeft other d) = true := by
  change provided (elaborateFormula Γ other) (fun q => checkTyped infer Γ Δ (.conj p q) d) = true
  rw [he]
  exact hd

theorem conjRight (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (other : Formula) (d : Proof Code)
    (he : elaborateFormula Γ other = some q)
    (hd : checkTyped infer Γ Δ (.conj q p) d = true) :
    checkTyped infer Γ Δ p (.conjRight other d) = true := by
  change provided (elaborateFormula Γ other) (fun q => checkTyped infer Γ Δ (.conj q p) d) = true
  rw [he]
  exact hd

theorem impElim (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (p q : TypedFormula Γ) (premise : Formula) (di dp : Proof Code)
    (he : elaborateFormula Γ premise = some q)
    (hi : checkTyped infer Γ Δ (.imp q p) di = true)
    (hp : checkTyped infer Γ Δ q dp = true) :
    checkTyped infer Γ Δ p (.impElim premise di dp) = true := by
  change provided (elaborateFormula Γ premise) (fun q =>
    checkTyped infer Γ Δ (.imp q p) di && checkTyped infer Γ Δ q dp) = true
  rw [he]
  change (checkTyped infer Γ Δ (.imp q p) di && checkTyped infer Γ Δ q dp) = true
  rw [hi, hp]
  rfl

theorem allElim (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (body : Formula) (argument : Term)
    (p : TypedFormula Γ) (q : TypedFormula (a :: Γ))
    (raw : Σ b, TypedTerm Γ b) (t : TypedTerm Γ a) (d : Proof Code)
    (hb : elaborateFormula (a :: Γ) body = some q)
    (he : elaborate Γ argument = some raw) (ht : expect a raw = some t)
    (hd : checkTyped infer Γ Δ (.all a q) d = true)
    (hq : typedFormulaEq (substFormula (single t) q) p = true) :
    checkTyped infer Γ Δ p (.allElim a body argument d) = true := by
  change provided (elaborateFormula (a :: Γ) body) (fun q =>
    provided (elaborate Γ argument) (fun r => provided (expect a r) (fun t =>
      checkTyped infer Γ Δ (.all a q) d && typedFormulaEq (substFormula (single t) q) p))) = true
  rw [hb]
  change provided (elaborate Γ argument) (fun r => provided (expect a r) (fun t =>
    checkTyped infer Γ Δ (.all a q) d && typedFormulaEq (substFormula (single t) q) p)) = true
  rw [he]
  change provided (expect a raw) (fun t =>
    checkTyped infer Γ Δ (.all a q) d && typedFormulaEq (substFormula (single t) q) p) = true
  rw [ht]
  change (checkTyped infer Γ Δ (.all a q) d && typedFormulaEq (substFormula (single t) q) p) = true
  rw [hd, hq]
  rfl

theorem eqRefl (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s t : TypedTerm Γ a)
    (h : typedFormulaEq (.eq s s) (.eq s t) = true) :
    checkTyped infer Γ Δ (.eq s t) .eqRefl = true := h

theorem eqSymm (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s t : TypedTerm Γ a) (d : Proof Code)
    (h : checkTyped infer Γ Δ (.eq t s) d = true) :
    checkTyped infer Γ Δ (.eq s t) (.eqSymm d) = true := h

theorem eqTrans (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (s t m : TypedTerm Γ a)
    (middle : Term) (raw : Σ b, TypedTerm Γ b) (ds dt : Proof Code)
    (he : elaborate Γ middle = some raw) (ht : expect a raw = some m)
    (hs : checkTyped infer Γ Δ (.eq s m) ds = true)
    (ht' : checkTyped infer Γ Δ (.eq m t) dt = true) :
    checkTyped infer Γ Δ (.eq s t) (.eqTrans middle ds dt) = true := by
  change provided (elaborate Γ middle) (fun r => provided (expect a r) (fun m =>
    checkTyped infer Γ Δ (.eq s m) ds && checkTyped infer Γ Δ (.eq m t) dt)) = true
  rw [he]
  change provided (expect a raw) (fun m =>
    checkTyped infer Γ Δ (.eq s m) ds && checkTyped infer Γ Δ (.eq m t) dt) = true
  rw [ht]
  change (checkTyped infer Γ Δ (.eq s m) ds && checkTyped infer Γ Δ (.eq m t) dt) = true
  rw [hs, ht']
  rfl

theorem eqSubst (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (a : Ty) (body : Formula) (left right : Term)
    (p : TypedFormula Γ) (q : TypedFormula (a :: Γ))
    (rawS rawT : Σ b, TypedTerm Γ b) (s t : TypedTerm Γ a) (de dp : Proof Code)
    (hb : elaborateFormula (a :: Γ) body = some q)
    (hs : elaborate Γ left = some rawS) (hst : expect a rawS = some s)
    (ht : elaborate Γ right = some rawT) (htt : expect a rawT = some t)
    (hde : checkTyped infer Γ Δ (.eq s t) de = true)
    (hdp : checkTyped infer Γ Δ (substFormula (single s) q) dp = true)
    (hq : typedFormulaEq (substFormula (single t) q) p = true) :
    checkTyped infer Γ Δ p (.eqSubst a body left right de dp) = true := by
  change provided (elaborateFormula (a :: Γ) body) (fun q =>
    provided (elaborate Γ left) (fun rS => provided (expect a rS) (fun s =>
    provided (elaborate Γ right) (fun rT => provided (expect a rT) (fun t =>
      checkTyped infer Γ Δ (.eq s t) de && checkTyped infer Γ Δ (substFormula (single s) q) dp &&
        typedFormulaEq (substFormula (single t) q) p))))) = true
  rw [hb]
  change provided (elaborate Γ left) (fun rS => provided (expect a rS) (fun s =>
    provided (elaborate Γ right) (fun rT => provided (expect a rT) (fun t =>
      checkTyped infer Γ Δ (.eq s t) de && checkTyped infer Γ Δ (substFormula (single s) q) dp &&
        typedFormulaEq (substFormula (single t) q) p)))) = true
  rw [hs]
  change provided (expect a rawS) (fun s =>
    provided (elaborate Γ right) (fun rT => provided (expect a rT) (fun t =>
      checkTyped infer Γ Δ (.eq s t) de && checkTyped infer Γ Δ (substFormula (single s) q) dp &&
        typedFormulaEq (substFormula (single t) q) p))) = true
  rw [hst]
  change provided (elaborate Γ right) (fun rT => provided (expect a rT) (fun t =>
    checkTyped infer Γ Δ (.eq s t) de && checkTyped infer Γ Δ (substFormula (single s) q) dp &&
      typedFormulaEq (substFormula (single t) q) p)) = true
  rw [ht]
  change provided (expect a rawT) (fun t =>
    checkTyped infer Γ Δ (.eq s t) de && checkTyped infer Γ Δ (substFormula (single s) q) dp &&
      typedFormulaEq (substFormula (single t) q) p) = true
  rw [htt]
  change (checkTyped infer Γ Δ (.eq s t) de &&
    checkTyped infer Γ Δ (substFormula (single s) q) dp && typedFormulaEq (substFormula (single t) q) p) = true
  rw [hde, hdp, hq]
  rfl

theorem beta (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (body : TypedTerm (a :: Γ) b)
    (t : TypedTerm Γ a) (rhs : TypedTerm Γ b)
    (h : typedFormulaEq (.eq (.app (.lam body) t) (substTerm (single t) body))
      (.eq (.app (.lam body) t) rhs) = true) :
    checkTyped infer Γ Δ (.eq (.app (.lam body) t) rhs) .beta = true := h

theorem fstPair (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s : TypedTerm Γ a) (t : TypedTerm Γ b) (rhs : TypedTerm Γ a)
    (h : typedFormulaEq (.eq (.fst (.pair s t)) s) (.eq (.fst (.pair s t)) rhs) = true) :
    checkTyped infer Γ Δ (.eq (.fst (.pair s t)) rhs) .fstPair = true := h

theorem sndPair (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s : TypedTerm Γ a) (t : TypedTerm Γ b) (rhs : TypedTerm Γ b)
    (h : typedFormulaEq (.eq (.snd (.pair s t)) t) (.eq (.snd (.pair s t)) rhs) = true) :
    checkTyped infer Γ Δ (.eq (.snd (.pair s t)) rhs) .sndPair = true := h

theorem prodExt (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s t : TypedTerm Γ (.prod a b)) (ds dt : Proof Code)
    (hs : checkTyped infer Γ Δ (.eq (.fst s) (.fst t)) ds = true)
    (ht : checkTyped infer Γ Δ (.eq (.snd s) (.snd t)) dt = true) :
    checkTyped infer Γ Δ (.eq s t) (.prodExt ds dt) = true := by
  change (checkTyped infer Γ Δ (.eq (.fst s) (.fst t)) ds &&
    checkTyped infer Γ Δ (.eq (.snd s) (.snd t)) dt) = true
  rw [hs, ht]
  rfl

theorem funExt (infer : RuleInference Code) (Γ : List Ty)
    (Δ : List (TypedFormula Γ)) (s t : TypedTerm Γ (.arrow a b)) (d : Proof Code)
    (h : checkTyped infer (a :: Γ) (NativeJointDerivation.shiftContext Δ)
      (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
        (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) d = true) :
    checkTyped infer Γ Δ (.eq s t) (.funExt d) = true := h

end Concise.NativeJointStructuralComposition

#print axioms Concise.NativeJointStructuralComposition.hyp
#print axioms Concise.NativeJointStructuralComposition.truth
#print axioms Concise.NativeJointStructuralComposition.absurd
#print axioms Concise.NativeJointStructuralComposition.conjLeft
#print axioms Concise.NativeJointStructuralComposition.conjRight
#print axioms Concise.NativeJointStructuralComposition.impElim
#print axioms Concise.NativeJointStructuralComposition.allElim
#print axioms Concise.NativeJointStructuralComposition.eqRefl
#print axioms Concise.NativeJointStructuralComposition.eqSymm
#print axioms Concise.NativeJointStructuralComposition.eqTrans
#print axioms Concise.NativeJointStructuralComposition.eqSubst
#print axioms Concise.NativeJointStructuralComposition.beta
#print axioms Concise.NativeJointStructuralComposition.fstPair
#print axioms Concise.NativeJointStructuralComposition.sndPair
#print axioms Concise.NativeJointStructuralComposition.prodExt
#print axioms Concise.NativeJointStructuralComposition.funExt
