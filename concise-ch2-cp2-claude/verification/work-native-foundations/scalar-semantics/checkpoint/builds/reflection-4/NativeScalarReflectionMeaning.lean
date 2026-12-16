import NativeJointScalarReflectionCore
import NativeScalarEqualityMeaning

/-! Mathlib-free reification and a soundness boundary for the existing scalar
reflection rule on polynomial-safe equality certificates. The full guarded
inverse rule is deliberately not claimed sound in this constructed ring. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeScalarReflectionMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore
universe u
variable {Scalar Index : Type u} {ops : ScalarOps Scalar}

def scalarEval (ops : ScalarOps Scalar) (ρ : Nat → Scalar) : NativeGeometryCore.Term → Scalar
  | .var i => ρ i
  | .zero => ops.zero
  | .one => ops.one
  | .neg a => ops.neg (scalarEval ops ρ a)
  | .add a b => ops.add (scalarEval ops ρ a) (scalarEval ops ρ b)
  | .mul a b => ops.mul (scalarEval ops ρ a) (scalarEval ops ρ b)
  | .inv a => ops.inv (scalarEval ops ρ a)
  | .conj a => ops.star (scalarEval ops ρ a)

def valuation (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ) :
    List (ScalarTerm Γ) → Nat → Scalar
  | [], _ => ops.zero
  | t :: _, 0 => (evalTerm ops t ρ)
  | _ :: atoms, n + 1 => valuation ops ρ atoms n

theorem atomIndex_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) (i : Nat)
    (h : atomIndex t atoms = some i) :
    valuation ops ρ atoms i = (evalTerm ops t ρ) := by
  induction atoms generalizing i with
  | nil => cases h
  | cons a atoms ih =>
    simp only [atomIndex] at h
    split at h
    next he =>
      cases Option.some.inj h
      subst t
      rfl
    next =>
      cases ha : atomIndex t atoms with
      | none => simp [ha] at h
      | some j =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        subst i
        exact ih j ha

theorem reifyAux_sound (ops : ScalarOps Scalar) {Γ : List Ty}
    (atoms : List (ScalarTerm Γ)) {ty : Ty} (t : TypedTerm Γ ty) :
    ∀ (hty : ty = .scalar) (ρ : Env Scalar Index Γ) (a : ArithmeticTerm),
      reifyAux atoms t = some a →
      scalarEval ops (valuation ops ρ atoms) a =
        (evalTerm ops (cast (congrArg (TypedTerm Γ) hty) t) ρ) := by
  induction atoms, t using reifyAux.induct with
  | case1 Γ atoms =>
    intro hty ρ a h
    cases hty
    simp only [reifyAux, Option.some.injEq] at h
    subst a
    rfl
  | case2 Γ atoms =>
    intro hty ρ a h
    cases hty
    simp only [reifyAux, Option.some.injEq] at h
    subst a
    rfl
  | case3 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change ops.neg (scalarEval ops _ b) = ops.neg _
      rw [ih rfl ρ b ht]
      simp only [cast_eq]
  | case4 Γ atoms s t ihs iht =>
    intro hty ρ a h
    cases hty
    cases hs : reifyAux atoms s with
    | none => simp [reifyAux, hs] at h
    | some b =>
      cases ht : reifyAux atoms t with
      | none => simp [reifyAux, hs, ht] at h
      | some c =>
        simp only [reifyAux, hs, ht] at h
        change some (NativeGeometryCore.Term.add b c) = some a at h
        cases Option.some.inj h
        change ops.add (scalarEval ops _ b) (scalarEval ops _ c) = ops.add _ _
        rw [ihs rfl ρ b hs, iht rfl ρ c ht]
        simp only [cast_eq]
  | case5 Γ atoms s t ihs iht =>
    intro hty ρ a h
    cases hty
    cases hs : reifyAux atoms s with
    | none => simp [reifyAux, hs] at h
    | some b =>
      cases ht : reifyAux atoms t with
      | none => simp [reifyAux, hs, ht] at h
      | some c =>
        simp only [reifyAux, hs, ht] at h
        change some (NativeGeometryCore.Term.mul b c) = some a at h
        cases Option.some.inj h
        change ops.mul (scalarEval ops _ b) (scalarEval ops _ c) = ops.mul _ _
        rw [ihs rfl ρ b hs, iht rfl ρ c ht]
        simp only [cast_eq]
  | case6 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change ops.inv (scalarEval ops _ b) = ops.inv _
      rw [ih rfl ρ b ht]
      simp only [cast_eq]
  | case7 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change ops.star (scalarEval ops _ b) = ops.star _
      rw [ih rfl ρ b ht]
      simp only [cast_eq]
  | case8 Γ atoms ty t hz ho hn ha hm hi hs =>
    intro hty ρ a h
    cases hty
    have fallback : reifyAux atoms t = (atomIndex t atoms).map NativeGeometryCore.Term.var := by
      cases t with
      | zero => exact False.elim (hz rfl HEq.rfl)
      | one => exact False.elim (ho rfl HEq.rfl)
      | neg t => exact False.elim (hn t rfl HEq.rfl)
      | add s t => exact False.elim (ha s t rfl HEq.rfl)
      | mul s t => exact False.elim (hm s t rfl HEq.rfl)
      | inv t => exact False.elim (hi t rfl HEq.rfl)
      | star t => exact False.elim (hs t rfl HEq.rfl)
      | bound _ => simp [reifyAux, atomTerm]
      | fst _ => simp [reifyAux, atomTerm]
      | snd _ => simp [reifyAux, atomTerm]
      | app _ _ => simp [reifyAux, atomTerm]
      | sum _ _ => simp [reifyAux, atomTerm]
      | ite _ _ _ => simp [reifyAux, atomTerm]
    rw [fallback] at h
    cases ht : atomIndex t atoms with
    | none => simp [ht] at h
    | some i =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst a
      exact atomIndex_sound ops ρ atoms t i ht


theorem reify_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) (a : ArithmeticTerm)
    (h : reify atoms t = some a) :
    scalarEval ops (valuation ops ρ atoms) a =
      (evalTerm ops t ρ) :=
  reifyAux_sound ops atoms t rfl ρ a h

theorem formulaAt_sound (ρ : Env Scalar Index Γ) (Δ : List (TypedFormula Γ))
    (i : Nat) (p : TypedFormula Γ) (h : formulaAt Δ i = some p)
    (hΔ : NativeJointDerivation.ContextHolds ops ρ Δ) : evalFormula ops p ρ := by
  induction Δ generalizing i with
  | nil => cases h
  | cons q Δ ih =>
    cases i with
    | zero =>
      cases Option.some.inj h
      exact hΔ.1
    | succ i => exact ih i h hΔ.2

theorem equation_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) (e : Equation)
    (h : equation atoms p = some e) (hp : evalFormula ops p ρ) :
    scalarEval ops (valuation ops ρ atoms) e.1 =
      scalarEval ops (valuation ops ρ atoms) e.2 := by
  unfold equation at h
  split at h
  next s t =>
    cases hs : reify atoms s with
    | none => simp [hs] at h
    | some a =>
      cases ht : reify atoms t with
      | none => simp [hs, ht] at h
      | some b =>
        simp only [hs, ht] at h
        change some (a, b) = some e at h
        cases Option.some.inj h
        rw [reify_sound ops ρ atoms s a hs, reify_sound ops ρ atoms t b ht]
        exact hp
  next => cases h

theorem selected_sound {α : Type} (ρ : Env Scalar Index Γ)
    (extract : TypedFormula Γ → Option α) (P : α → Prop)
    (hextract : ∀ p a, extract p = some a → evalFormula ops p ρ → P a)
    (Δ : List (TypedFormula Γ)) (indices : List Nat) (values : List α)
    (hΔ : NativeJointDerivation.ContextHolds ops ρ Δ)
    (h : selected extract Δ indices = some values) : ∀ a ∈ values, P a := by
  induction indices generalizing values with
  | nil =>
    cases Option.some.inj h
    intro a ha
    cases ha
  | cons i indices ih =>
    cases hp : formulaAt Δ i with
    | none => simp [selected, hp] at h
    | some p =>
      cases he : extract p with
      | none => simp [selected, hp, he] at h
      | some b =>
        cases hr : selected extract Δ indices with
        | none => simp [selected, hp, hr] at h
        | some rest =>
          simp only [selected, hp, hr] at h
          change (extract p >>= fun a => some (a :: rest)) = some values at h
          rw [he] at h
          change some (b :: rest) = some values at h
          cases Option.some.inj h
          intro a ha
          cases ha with
          | head => exact hextract p b he (formulaAt_sound ρ Δ i p hp hΔ)
          | tail _ ha => exact ih rest hr a ha




open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
variable {Idx : Type} {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)
variable (inverse : NativeScalarOperatorRing.Scalar G J → NativeScalarOperatorRing.Scalar G J)

def operatorOps : ScalarOps (NativeScalarOperatorRing.Scalar G J) where
  zero := 0
  one := 1
  neg := Neg.neg
  add := HAdd.hAdd
  mul := HMul.hMul
  inv := inverse
  star := NativeScalarOperatorRing.star G J K

theorem scalarEval_operator (ρ : Nat → NativeScalarOperatorRing.Scalar G J) (t : NativeGeometryCore.Term) :
    scalarEval (operatorOps G J K inverse) ρ t =
      NativeScalarPolynomialMeaning.evalTerm G J K inverse ρ t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | neg a ih => exact congrArg Neg.neg ih
  | add a b iha ihb => exact congrArgTwo HAdd.hAdd iha ihb
  | mul a b iha ihb => exact congrArgTwo HMul.hMul iha ihb
  | inv a ih => exact congrArg inverse ih
  | conj a ih => exact congrArg (NativeScalarOperatorRing.star G J K) ih

local notation "O" => operatorOps G J K inverse

theorem inferTyped_sound (ρ : Env (NativeScalarOperatorRing.Scalar G J) Idx Γ)
    (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) (p : TypedFormula Γ)
    (hsafe : ∀ equations, selected (equation atoms) Δ equationIndices = some equations →
      NativeScalarEqualityMeaning.PolynomialSafe equations proof)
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
            have hequations : NativeScalarEqualityMeaning.EqHolds G J K inverse (valuation O ρ atoms) equations := by
              intro e hm
              have he' := heq e hm
              simpa only [scalarEval_operator] using he'
            have equality := NativeScalarEqualityMeaning.check_sound G J K inverse (valuation O ρ atoms)
              guards equations proof a b hequations (hsafe equations he) hc
            rw [← scalarEval_operator G J K inverse _ a, ← scalarEval_operator G J K inverse _ b,
              reify_sound O ρ atoms s a ha, reify_sound O ρ atoms t b hb] at equality
            exact equality
          next => cases h

/-- A syntactic condition on the actual arithmetic proof after existing reification.
It adds no mathematical axiom or inference rule. -/
def RulePolynomialSafe (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) : Prop :=
  ∀ atoms equations, atomTerms Γ code.atoms = some atoms →
    selected (equation atoms) Δ code.equationIndices = some equations →
    NativeScalarEqualityMeaning.PolynomialSafe equations code.proof

/-- Soundness of the actual unchanged reflection inference, restricted to the
stated polynomial-safe fragment, in the constructed operator scalar carrier. -/
theorem rule_sound (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ)
    (hsafe : RulePolynomialSafe Γ Δ code) (h : inferRule Γ Δ code = some p)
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
        exact inferTyped_sound G J K inverse ρ atoms Δ code.equationIndices code.guardIndices
          code.proof s t p (fun equations he => hsafe atoms equations ha he) h hΔ

end Concise.NativeScalarReflectionMeaning
