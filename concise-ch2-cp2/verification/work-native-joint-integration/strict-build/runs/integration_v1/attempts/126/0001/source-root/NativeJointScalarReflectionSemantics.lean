import NativeJointScalarReflectionCore
import Concise.NativeEqualitySemantics

/-! Scalar reflection is sound only in an explicitly supplied complex
interpretation. These preservation laws are visible model assumptions, not
facts smuggled into the computational rule or derived from logical syntax. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointScalarReflectionSemantics
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore
universe u

structure ComplexInterpretation {Scalar : Type u} (ops : ScalarOps Scalar) where
  readout : Scalar → ℂ
  injective : Function.Injective readout
  map_zero : readout ops.zero = 0
  map_one : readout ops.one = 1
  map_neg : ∀ x, readout (ops.neg x) = - readout x
  map_add : ∀ x y, readout (ops.add x y) = readout x + readout y
  map_mul : ∀ x y, readout (ops.mul x y) = readout x * readout y
  map_inv : ∀ x, readout (ops.inv x) = (readout x)⁻¹
  map_star : ∀ x, readout (ops.star x) = star (readout x)

variable {Scalar Index : Type u} {ops : ScalarOps Scalar}

def valuation (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ) :
    List (ScalarTerm Γ) → Nat → ℂ
  | [], _ => 0
  | t :: _, 0 => I.readout (evalTerm ops t ρ)
  | _ :: atoms, n + 1 => valuation I ρ atoms n

theorem atomIndex_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) (i : Nat)
    (h : atomIndex t atoms = some i) :
    valuation I ρ atoms i = I.readout (evalTerm ops t ρ) := by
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

theorem reifyAux_sound (I : ComplexInterpretation ops) {Γ : List Ty}
    (atoms : List (ScalarTerm Γ)) {ty : Ty} (t : TypedTerm Γ ty) :
    ∀ (hty : ty = .scalar) (ρ : Env Scalar Index Γ) (a : ArithmeticTerm),
      reifyAux atoms t = some a →
      NativeGeometrySemantics.evalTerm (valuation I ρ atoms) a =
        I.readout (evalTerm ops (cast (congrArg (TypedTerm Γ) hty) t) ρ) := by
  induction atoms, t using reifyAux.induct with
  | case1 Γ atoms =>
    intro hty ρ a h
    cases hty
    simp only [reifyAux, Option.some.injEq] at h
    subst a
    exact I.map_zero.symm
  | case2 Γ atoms =>
    intro hty ρ a h
    cases hty
    simp only [reifyAux, Option.some.injEq] at h
    subst a
    exact I.map_one.symm
  | case3 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change -NativeGeometrySemantics.evalTerm _ b = I.readout (ops.neg _)
      rw [ih rfl ρ b ht, I.map_neg]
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
        change NativeGeometrySemantics.evalTerm _ b + NativeGeometrySemantics.evalTerm _ c = I.readout (ops.add _ _)
        rw [ihs rfl ρ b hs, iht rfl ρ c ht, I.map_add]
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
        change NativeGeometrySemantics.evalTerm _ b * NativeGeometrySemantics.evalTerm _ c = I.readout (ops.mul _ _)
        rw [ihs rfl ρ b hs, iht rfl ρ c ht, I.map_mul]
        simp only [cast_eq]
  | case6 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change (NativeGeometrySemantics.evalTerm _ b)⁻¹ = I.readout (ops.inv _)
      rw [ih rfl ρ b ht, I.map_inv]
      simp only [cast_eq]
  | case7 Γ atoms t ih =>
    intro hty ρ a h
    cases hty
    cases ht : reifyAux atoms t with
    | none => simp [reifyAux, ht] at h
    | some b =>
      simp only [reifyAux, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change star (NativeGeometrySemantics.evalTerm _ b) = I.readout (ops.star _)
      rw [ih rfl ρ b ht, I.map_star]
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
      exact atomIndex_sound I ρ atoms t i ht


theorem reify_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) (a : ArithmeticTerm)
    (h : reify atoms t = some a) :
    NativeGeometrySemantics.evalTerm (valuation I ρ atoms) a =
      I.readout (evalTerm ops t ρ) :=
  reifyAux_sound I atoms t rfl ρ a h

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

theorem equation_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) (e : Equation)
    (h : equation atoms p = some e) (hp : evalFormula ops p ρ) :
    NativeGeometrySemantics.evalTerm (valuation I ρ atoms) e.1 =
      NativeGeometrySemantics.evalTerm (valuation I ρ atoms) e.2 := by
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
        rw [reify_sound I ρ atoms s a hs, reify_sound I ρ atoms t b ht]
        exact congrArg I.readout hp
  next => cases h

theorem guardTerm_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) (a : ArithmeticTerm)
    (h : guardTerm atoms p = some a) (hp : evalFormula ops p ρ) :
    NativeGeometrySemantics.evalTerm (valuation I ρ atoms) a ≠ 0 := by
  unfold guardTerm at h
  split at h
  next t =>
    intro hz
    have ht : I.readout (evalTerm ops t ρ) = I.readout ops.zero :=
      (reify_sound I ρ atoms t a h).symm.trans (hz.trans I.map_zero.symm)
    exact hp (I.injective ht)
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


theorem inferTyped_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) (p : TypedFormula Γ)
    (h : inferTyped atoms Δ equationIndices guardIndices proof s t = some p)
    (hΔ : NativeJointDerivation.ContextHolds ops ρ Δ) : evalFormula ops p ρ := by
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
            have hguards : NativeGeometrySemantics.ContextHolds (valuation I ρ atoms) guards :=
              selected_sound ρ (guardTerm atoms) _ (guardTerm_sound I ρ atoms) Δ
                guardIndices guards hΔ hg
            have hequations : NativeIdealSemantics.EqHolds (valuation I ρ atoms) equations :=
              selected_sound ρ (equation atoms) _ (equation_sound I ρ atoms) Δ
                equationIndices equations hΔ he
            have equality := NativeEqualitySemantics.check_sound (valuation I ρ atoms)
              guards equations proof a b hguards hequations hc
            rw [reify_sound I ρ atoms s a ha, reify_sound I ρ atoms t b hb] at equality
            exact I.injective equality
          next => cases h

theorem ruleSound (I : ComplexInterpretation ops) :
    NativeJointExtensible.RuleSound (Index := Index) ops inferRule := by
  intro Γ Δ code p h ρ hΔ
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
        exact inferTyped_sound I ρ atoms Δ code.equationIndices code.guardIndices
          code.proof s t p h hΔ

theorem checked_sound (I : ComplexInterpretation ops)
    (proof : NativeJointExtensible.Proof RuleCode) (formula : Formula)
    (h : NativeJointExtensible.check inferRule proof formula = true) :
    RawHolds (Index := Index) ops .nil formula :=
  NativeJointExtensible.check_sound ops (ruleSound I) proof formula h

end Concise.NativeJointScalarReflectionSemantics
