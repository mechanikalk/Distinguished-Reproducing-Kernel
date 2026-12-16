import NativeScalarReflectionMeaning

/-! Empty guard selection is sufficient: successful normalization then cannot
contain inverse syntax. This removes the per-ideal restriction from successful
guard-free scalar certificates, without asserting any field inverse law. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeScalarGuardFreeMeaning
open NativeGeometryCore NativeIdealCore NativeEqualityCore
open NativeScalarOperatorRing NativeScalarPolynomialMeaning NativeScalarEqualityMeaning
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
universe u

theorem covers_empty (terms : Context) (h : covers [] terms = true) : terms = [] := by
  cases terms with
  | nil => rfl
  | cons a rest => simp [covers,member] at h

theorem rationalAdd_guards (p q : RationalNF) : (rationalAdd p q).guards = p.guards ++ q.guards := by
  unfold rationalAdd; split <;> rfl

theorem inverseFree_of_empty_guards (t : Term) (h : (normalize t).guards = []) : InverseFree t := by
  induction t with
  | var i => trivial
  | zero => trivial
  | one => trivial
  | neg a ih => exact ih h
  | add a b iha ihb =>
    have hh : (normalize a).guards ++ (normalize b).guards = [] := by
      simpa only [normalize,rationalAdd_guards] using h
    exact ⟨iha (List.append_eq_nil_iff.mp hh).1,ihb (List.append_eq_nil_iff.mp hh).2⟩
  | mul a b iha ihb =>
    exact ⟨iha (List.append_eq_nil_iff.mp h).1,ihb (List.append_eq_nil_iff.mp h).2⟩
  | inv a ih =>
    have hh : [a] = [] := (List.append_eq_nil_iff.mp h).2
    cases hh
  | conj a ih => exact ih h

theorem checkEq_empty_inverseFree (a b : Term) (h : checkEq [] a b = true) :
    InverseFree a ∧ InverseFree b := by
  simp only [checkEq,Bool.and_eq_true] at h
  have hg := List.append_eq_nil_iff.mp (covers_empty _ h.1)
  exact ⟨inverseFree_of_empty_guards a hg.1,inverseFree_of_empty_guards b hg.2⟩

variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)
variable (inverse : Carrier G J → Carrier G J)
local notation "E" => NativeScalarPolynomialMeaning.evalTerm G J K inverse

theorem ideal_empty_sound (ρ : Nat → Carrier G J) (equations : List Equation)
    (multipliers : List Term) (a b : Term) (he : EqHolds G J K inverse ρ equations)
    (h : NativeIdealCore.check [] equations multipliers a b = true) : E ρ a = E ρ b := by
  have hh := h
  simp only [NativeIdealCore.check,Bool.and_eq_true] at hh
  exact ideal_check_sound G J K inverse ρ [] equations multipliers a b
    (checkEq_empty_inverseFree _ _ hh.2) he h
theorem infer_empty_sound (ρ : Nat → Carrier G J) (equations : List Equation)
    (he : EqHolds G J K inverse ρ equations) (p : NativeEqualityCore.Proof) :
    ResultHolds G J K inverse ρ (NativeEqualityCore.infer [] equations p) := by
  induction p with
  | premise i =>
    intro e h
    exact he e (lookup_mem i equations e h)
  | ideal a b m =>
    intro e h
    simp only [NativeEqualityCore.infer] at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact ideal_empty_sound G J K inverse ρ equations m a b he hc
    next => cases h
  | refl t =>
    intro e h
    cases Option.some.inj h
    rfl
  | symm p ih =>
    intro e h
    cases hp : NativeEqualityCore.infer [] equations p with
    | none => simp [NativeEqualityCore.infer, hp] at h
    | some a =>
      simp only [NativeEqualityCore.infer, hp, Option.map_some] at h
      cases Option.some.inj h
      exact (ih a hp).symm
  | trans p q ihp ihq => exact join_sound G J K inverse ρ _ _ ihp ihq
  | neg p ih => exact unary_sound G J K inverse ρ .neg Neg.neg (fun _ => rfl) _ ih
  | add p q ihp ihq => exact binary_sound G J K inverse ρ .add (· + ·) (fun _ _ => rfl) _ _ ihp ihq
  | mul p q ihp ihq => exact binary_sound G J K inverse ρ .mul (· * ·) (fun _ _ => rfl) _ _ ihp ihq
  | inv p ih => exact unary_sound G J K inverse ρ .inv inverse (fun _ => rfl) _ ih
  | conj p ih => exact unary_sound G J K inverse ρ .conj (star G J K) (fun _ => rfl) _ ih

theorem check_empty_sound (ρ : Nat → Carrier G J) (equations : List Equation)
    (p : NativeEqualityCore.Proof) (a b : Term) (he : EqHolds G J K inverse ρ equations)
    (h : NativeEqualityCore.check [] equations p a b = true) :
    E ρ a = E ρ b := infer_empty_sound G J K inverse ρ equations he p (a,b) (of_decide_eq_true h)



open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointScalarReflectionCore
open NativeScalarReflectionMeaning
variable {Idx : Type}
local notation "O" => operatorOps G J K inverse

theorem inferTyped_empty_sound (ρ : Env (NativeScalarOperatorRing.Scalar G J) Idx Γ)
    (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) (p : TypedFormula Γ)
    (h : inferTyped atoms Δ equationIndices [] proof s t = some p)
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
        simp only [inferTyped, ha, hb, he, selected] at h
        change (if NativeEqualityCore.check [] equations proof a b then
          some (TypedFormula.eq s t) else none) = some p at h
        split at h
        next hc =>
          cases Option.some.inj h
          have heq := selected_sound ρ (equation atoms) _ (equation_sound O ρ atoms) Δ
              equationIndices equations hΔ he
          have hequations : EqHolds G J K inverse (valuation O ρ atoms) equations := by
            intro e hm
            have he' := heq e hm
            simpa only [scalarEval_operator] using he'
          have equality := check_empty_sound G J K inverse (valuation O ρ atoms)
            equations proof a b hequations hc
          rw [← scalarEval_operator G J K inverse _ a, ← scalarEval_operator G J K inverse _ b,
            reify_sound O ρ atoms s a ha, reify_sound O ρ atoms t b hb] at equality
          exact equality
        next => cases h

theorem rule_empty_sound (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ)
    (hguard : code.guardIndices = []) (h : inferRule Γ Δ code = some p)
    (ρ : Env (NativeScalarOperatorRing.Scalar G J) Idx Γ)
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
        rw [hguard] at h
        exact inferTyped_empty_sound G J K inverse ρ atoms Δ code.equationIndices
          code.proof s t p h hΔ

/-- A restriction of the existing inference function, not an added arithmetic rule. -/
def inferGuardFree : NativeJointExtensible.RuleInference RuleCode := fun Γ Δ code =>
  if code.guardIndices = [] then NativeJointScalarReflectionCore.inferRule Γ Δ code else none

theorem inferGuardFree_sound : NativeJointExtensible.RuleSound (Index := Idx) O inferGuardFree := by
  intro Γ Δ code p h ρ hΔ
  unfold inferGuardFree at h
  split at h
  next hg => exact rule_empty_sound G J K inverse Γ Δ code p hg h ρ hΔ
  next => cases h

end Concise.NativeScalarGuardFreeMeaning
