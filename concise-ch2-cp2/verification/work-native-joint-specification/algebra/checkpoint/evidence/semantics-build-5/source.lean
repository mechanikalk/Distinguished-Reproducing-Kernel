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

theorem reify_sound (I : ComplexInterpretation ops) (ρ : Env Scalar Index Γ)
    (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) (a : ArithmeticTerm)
    (h : reify atoms t = some a) :
    NativeGeometrySemantics.evalTerm (valuation I ρ atoms) a =
      I.readout (evalTerm ops t ρ) := by
  induction t using reify.induct generalizing a with
  | case1 =>
    simp only [reify, Option.some.injEq] at h
    subst a
    exact I.map_zero.symm
  | case2 =>
    simp only [reify, Option.some.injEq] at h
    subst a
    exact I.map_one.symm
  | case3 t ih =>
    cases ht : reify atoms t with
    | none => simp [reify, ht] at h
    | some b =>
      simp only [reify, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change -NativeGeometrySemantics.evalTerm _ b = I.readout (ops.neg _)
      rw [ih b ht, I.map_neg]
  | case4 s t ihs iht =>
    cases hs : reify atoms s with
    | none => simp [reify, hs] at h
    | some b =>
      cases ht : reify atoms t with
      | none => simp [reify, hs, ht] at h
      | some c =>
        simp only [reify, hs, ht] at h
        change some (NativeGeometryCore.Term.add b c) = some a at h
        cases Option.some.inj h
        change NativeGeometrySemantics.evalTerm _ b + NativeGeometrySemantics.evalTerm _ c = I.readout (ops.add _ _)
        rw [ihs b hs, iht c ht, I.map_add]
  | case5 s t ihs iht =>
    cases hs : reify atoms s with
    | none => simp [reify, hs] at h
    | some b =>
      cases ht : reify atoms t with
      | none => simp [reify, hs, ht] at h
      | some c =>
        simp only [reify, hs, ht] at h
        change some (NativeGeometryCore.Term.mul b c) = some a at h
        cases Option.some.inj h
        change NativeGeometrySemantics.evalTerm _ b * NativeGeometrySemantics.evalTerm _ c = I.readout (ops.mul _ _)
        rw [ihs b hs, iht c ht, I.map_mul]
  | case6 t ih =>
    cases ht : reify atoms t with
    | none => simp [reify, ht] at h
    | some b =>
      simp only [reify, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change (NativeGeometrySemantics.evalTerm _ b)⁻¹ = I.readout (ops.inv _)
      rw [ih b ht, I.map_inv]
  | case7 t ih =>
    cases ht : reify atoms t with
    | none => simp [reify, ht] at h
    | some b =>
      simp only [reify, ht, Option.map_some, Option.some.injEq] at h
      subst a
      change star (NativeGeometrySemantics.evalTerm _ b) = I.readout (ops.star _)
      rw [ih b ht, I.map_star]
  | case8 t hz ho hn ha hm hi hs =>
    have fallback : reify atoms t = (atomIndex t atoms).map NativeGeometryCore.Term.var := by
      cases t with
      | zero => exact False.elim (hz rfl)
      | one => exact False.elim (ho rfl)
      | neg t => exact False.elim (hn t rfl)
      | add s t => exact False.elim (ha s t rfl)
      | mul s t => exact False.elim (hm s t rfl)
      | inv t => exact False.elim (hi t rfl)
      | star t => exact False.elim (hs t rfl)
      | bound _ => simp only [reify]
      | fst _ => simp only [reify]
      | snd _ => simp only [reify]
      | app _ _ => simp only [reify]
      | sum _ _ => simp only [reify]
      | ite _ _ _ => simp only [reify]
    rw [fallback] at h
    cases ht : atomIndex t atoms with
    | none => simp [ht] at h
    | some i =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst a
      exact atomIndex_sound I ρ atoms t i ht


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

end Concise.NativeJointScalarReflectionSemantics
