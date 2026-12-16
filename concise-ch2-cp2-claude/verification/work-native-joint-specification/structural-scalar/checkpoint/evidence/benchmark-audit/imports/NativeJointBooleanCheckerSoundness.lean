import NativeJointBooleanChecker

/-! Every successful Boolean check yields an existing logical derivation.
Semantic soundness therefore retains precisely the explicit RuleSound model
premise; no new inference rule is added. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointBooleanChecker
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference Derivation RuleSound)
open NativeJointDerivation (shiftContext)

theorem provided_true {value : Option α} {next : α → Bool}
    (h : provided value next = true) : ∃ x, value = some x ∧ next x = true := by
  cases value with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem lookupFormula_derivation (inferRule : RuleInference RuleCode)
    (Γ : List Ty) (Δ : List (TypedFormula Γ)) (n : Nat) (p : TypedFormula Γ)
    (h : lookupFormula Δ n = some p) : Nonempty (Derivation inferRule Γ Δ p) := by
  induction Δ generalizing n with
  | nil => cases h
  | cons q Δ ih =>
    cases n with
    | zero => cases h; exact ⟨.hyp⟩
    | succ n =>
      obtain ⟨d⟩ := ih n h
      exact ⟨.weaken d⟩

theorem checkTyped_derivation (inferRule : RuleInference RuleCode)
    (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ)
    (proof : Proof RuleCode) (h : checkTyped inferRule Γ Δ p proof = true) :
    Nonempty (Derivation inferRule Γ Δ p) := by
  induction proof generalizing Γ with
  | rule code =>
    obtain ⟨q, hq, he⟩ := provided_true h
    have hp : q = p := of_decide_eq_true he
    cases hp
    exact ⟨.rule code hq⟩
  | hyp n =>
    obtain ⟨q, hq, he⟩ := provided_true h
    have hp : q = p := of_decide_eq_true he
    cases hp
    exact lookupFormula_derivation inferRule Γ Δ n _ hq
  | truth =>
    have hp : TypedFormula.truth = p := of_decide_eq_true h
    cases hp
    exact ⟨.truth⟩
  | absurd d ih =>
    obtain ⟨dd⟩ := ih Γ Δ .falsity h
    exact ⟨.absurd dd⟩
  | conjIntro dp dq ihp ihq =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a b
    obtain ⟨hp,hq⟩ := and_true h
    obtain ⟨p'⟩ := ihp Γ Δ a hp
    obtain ⟨q'⟩ := ihq Γ Δ b hq
    exact ⟨.conjIntro p' q'⟩
  | conjLeft other d ih =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨d'⟩ := ih Γ Δ (.conj p q) hq
    exact ⟨.conjLeft d'⟩
  | conjRight other d ih =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨d'⟩ := ih Γ Δ (.conj q p) hq
    exact ⟨.conjRight d'⟩
  | impIntro d ih =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a b
    obtain ⟨d'⟩ := ih Γ (a :: Δ) b h
    exact ⟨.impIntro d'⟩
  | impElim premise di dp ihi ihp =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨hi,hp⟩ := and_true hq
    obtain ⟨di'⟩ := ihi Γ Δ (.imp q p) hi
    obtain ⟨dp'⟩ := ihp Γ Δ q hp
    exact ⟨.impElim di' dp'⟩
  | allIntro d ih =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a body
    obtain ⟨d'⟩ := ih (a :: Γ) (shiftContext Δ) body h
    exact ⟨.allIntro d'⟩
  | allElim a body argument d ih =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨raw, _, hr⟩ := provided_true hq
    obtain ⟨t, _, ht⟩ := provided_true hr
    obtain ⟨hd,he⟩ := and_true ht
    obtain ⟨d'⟩ := ih Γ Δ (.all a q) hd
    have hp : substFormula (single t) q = p := of_decide_eq_true he
    cases hp
    exact ⟨.allElim t d'⟩
  | exIntro argument d ih =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a body
    obtain ⟨raw, _, hr⟩ := provided_true h
    obtain ⟨t, _, ht⟩ := provided_true hr
    obtain ⟨d'⟩ := ih Γ Δ (substFormula (single t) body) ht
    exact ⟨.exIntro t d'⟩
  | exElim a body de db ihe ihb =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨he,hb⟩ := and_true hq
    obtain ⟨de'⟩ := ihe Γ Δ (.ex a q) he
    obtain ⟨db'⟩ := ihb (a :: Γ) (q :: shiftContext Δ) (renameFormula (fun v => .succ v) p) hb
    exact ⟨.exElim de' db'⟩
  | eqRefl =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a s t
    have hp : TypedFormula.eq s s = .eq s t := of_decide_eq_true h
    exact hp ▸ ⟨.eqRefl s⟩
  | eqSymm d ih =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a s t
    obtain ⟨d'⟩ := ih Γ Δ (.eq t s) h
    exact ⟨.eqSymm d'⟩
  | eqTrans middle ds dt ihs iht =>
    cases p <;> simp only [checkTyped, Bool.false_eq_true] at h
    rename_i a s t
    obtain ⟨raw, _, hr⟩ := provided_true h
    obtain ⟨m, _, hm⟩ := provided_true hr
    obtain ⟨hs,ht⟩ := and_true hm
    obtain ⟨ds'⟩ := ihs Γ Δ (.eq s m) hs
    obtain ⟨dt'⟩ := iht Γ Δ (.eq m t) ht
    exact ⟨.eqTrans ds' dt'⟩
  | eqSubst a body left right de dp ihe ihp =>
    obtain ⟨q, _, hq⟩ := provided_true h
    obtain ⟨rs, _, hrs⟩ := provided_true hq
    obtain ⟨s, _, hs⟩ := provided_true hrs
    obtain ⟨rt, _, hrt⟩ := provided_true hs
    obtain ⟨t, _, ht⟩ := provided_true hrt
    obtain ⟨hd,he⟩ := and_true ht
    obtain ⟨heq,hp⟩ := and_true hd
    obtain ⟨de'⟩ := ihe Γ Δ (.eq s t) heq
    obtain ⟨dp'⟩ := ihp Γ Δ (substFormula (single s) q) hp
    have result : Derivation inferRule Γ Δ (substFormula (single t) q) :=
      @Derivation.eqSubst RuleCode inferRule a Γ Δ s t q de' dp'
    have ep : substFormula (single t) q = p := of_decide_eq_true he
    exact ep ▸ ⟨result⟩
  | beta =>
    simp only [checkTyped] at h
    split at h <;> try contradiction
    rename_i a b body t rhs
    have hp := of_decide_eq_true h
    exact hp ▸ ⟨Derivation.beta body t⟩
  | fstPair =>
    simp only [checkTyped] at h
    split at h <;> try contradiction
    rename_i a b s t rhs
    have hp := of_decide_eq_true h
    exact hp ▸ ⟨Derivation.fstPair s t⟩
  | sndPair =>
    simp only [checkTyped] at h
    split at h <;> try contradiction
    rename_i a b s t rhs
    have hp := of_decide_eq_true h
    exact hp ▸ ⟨Derivation.sndPair s t⟩
  | prodExt ds dt ihs iht =>
    simp only [checkTyped] at h
    split at h <;> try contradiction
    rename_i a b s t
    obtain ⟨hs,ht⟩ := and_true h
    obtain ⟨ds'⟩ := ihs Γ Δ (.eq (.fst s) (.fst t)) hs
    obtain ⟨dt'⟩ := iht Γ Δ (.eq (.snd s) (.snd t)) ht
    exact ⟨.prodExt ds' dt'⟩
  | funExt d ih =>
    simp only [checkTyped] at h
    split at h <;> try contradiction
    rename_i a b s t
    obtain ⟨d'⟩ := ih (a :: Γ) (shiftContext Δ)
      (.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
        (.app (renameTerm (fun v => .succ v) t) (.bound .zero))) h
    exact ⟨.funExt d'⟩

theorem check_derivation (inferRule : RuleInference RuleCode)
    (proof : Proof RuleCode) (formula : Formula) (h : check inferRule proof formula = true) :
    ∃ p, elaborateFormula [] formula = some p ∧ Nonempty (Derivation inferRule [] [] p) := by
  obtain ⟨p,hp,hd⟩ := provided_true h
  exact ⟨p,hp,checkTyped_derivation inferRule [] [] p proof hd⟩

theorem check_sound {RuleCode : Type} {inferRule : RuleInference RuleCode} (ops : ScalarOps Scalar) (hr : RuleSound (Index := Index) ops inferRule)
    (proof : Proof RuleCode) (formula : Formula) (h : check inferRule proof formula = true) :
    RawHolds (Index := Index) ops .nil formula := by
  obtain ⟨p,hp,⟨d⟩⟩ := check_derivation inferRule proof formula h
  exact ⟨p,hp,NativeJointExtensible.closed_sound ops hr d⟩

end Concise.NativeJointBooleanChecker
