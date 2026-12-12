import NativeScalarPolynomialMeaning
import Concise.NativeEqualityCore

/-! The existing equality checker is sound on proofs whose ideal leaves are
inverse-free. Congruence of an arbitrary total inverse function remains valid;
no nonzero-to-invertible inference is asserted for the operator ring. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeScalarEqualityMeaning
open NativeGeometryCore NativeIdealCore NativeEqualityCore
open NativeScalarOperatorRing NativeScalarPolynomialMeaning
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)
variable (inverse : Carrier G J → Carrier G J)

/-- Exact syntactic restriction on arithmetic-normalization leaves only. -/
def PolynomialSafe (equations : List Equation) : NativeEqualityCore.Proof → Prop
  | .premise _ | .refl _ => True
  | .ideal a b multipliers => InverseFree (difference a b) ∧ InverseFree (combination equations multipliers)
  | .symm p | .neg p | .inv p | .conj p => PolynomialSafe equations p
  | .trans p q | .add p q | .mul p q => PolynomialSafe equations p ∧ PolynomialSafe equations q

local notation "E" => NativeScalarPolynomialMeaning.evalTerm G J K inverse

def EqHolds (ρ : Nat → Carrier G J) (equations : List Equation) : Prop :=
  ∀ e ∈ equations, E ρ e.1 = E ρ e.2

def ResultHolds (ρ : Nat → Carrier G J) (result : Option Equation) : Prop :=
  ∀ e, result = some e → E ρ e.1 = E ρ e.2

theorem eval_combination_zero (ρ : Nat → Carrier G J) (es : List Equation)
    (ms : List Term) (hes : EqHolds G J K inverse ρ es) : E ρ (combination es ms) = 0 := by
  induction es generalizing ms with
  | nil => rfl
  | cons e es ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have he := hes e (List.Mem.head _)
      have ht : EqHolds G J K inverse ρ es := fun a ha => hes a (List.Mem.tail _ ha)
      simp only [combination,evalTerm,diff,difference,he,add_neg_cancel,mul_zero,Lean.Grind.AddCommMonoid.zero_add]
      exact ih ms ht

theorem ideal_check_sound (ρ : Nat → Carrier G J) (guards : Context) (equations : List Equation)
    (multipliers : List Term) (a b : Term)
    (hf : InverseFree (difference a b) ∧ InverseFree (combination equations multipliers))
    (he : EqHolds G J K inverse ρ equations)
    (h : NativeIdealCore.check guards equations multipliers a b = true) : E ρ a = E ρ b := by
  simp only [NativeIdealCore.check,Bool.and_eq_true] at h
  have hc := checkEq_sound G J K inverse ρ guards _ _ hf.1 hf.2 h.2
  rw [eval_combination_zero G J K inverse ρ equations multipliers he] at hc
  change E ρ a + -E ρ b = 0 at hc
  grind

theorem lookup_mem (i : Nat) (es : List Equation) (e : Equation)
    (h : lookup i es = some e) : e ∈ es := by
  induction es generalizing i with
  | nil => cases i <;> cases h
  | cons a es ih =>
    cases i with
    | zero =>
      cases Option.some.inj h
      exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (ih i h)

theorem unary_sound (ρ : Nat → Carrier G J) (f : Term → Term) (F : Carrier G J → Carrier G J)
    (hf : ∀ t, E ρ (f t) = F (E ρ t))
    (r : Option Equation) (hr : ResultHolds G J K inverse ρ r) : ResultHolds G J K inverse ρ (unary f r) := by
  intro e he
  cases r with
  | none => simp [unary] at he
  | some a =>
    cases Option.some.inj he
    rw [hf, hf]
    exact congrArg F (hr a rfl)

theorem binary_sound (ρ : Nat → Carrier G J) (f : Term → Term → Term) (F : Carrier G J → Carrier G J → Carrier G J)
    (hf : ∀ a b, E ρ (f a b) = F (E ρ a) (E ρ b))
    (r s : Option Equation) (hr : ResultHolds G J K inverse ρ r) (hs : ResultHolds G J K inverse ρ s) :
    ResultHolds G J K inverse ρ (binary f r s) := by
  intro e he
  cases r with
  | none => simp [binary] at he
  | some a =>
    cases s with
    | none => simp [binary] at he
    | some b =>
      cases Option.some.inj he
      rw [hf, hf]
      exact congrArgTwo F (hr a rfl) (hs b rfl)

theorem join_sound (ρ : Nat → Carrier G J) (r s : Option Equation)
    (hr : ResultHolds G J K inverse ρ r) (hs : ResultHolds G J K inverse ρ s) :
    ResultHolds G J K inverse ρ (join r s) := by
  intro e he
  cases r with
  | none => simp [join] at he
  | some a =>
    cases s with
    | none => simp [join] at he
    | some b =>
      simp only [join] at he
      split at he
      next hab =>
        cases Option.some.inj he
        exact (hr a rfl).trans ((congrArg (E ρ) hab).trans (hs b rfl))
      next => cases he

theorem infer_sound (ρ : Nat → Carrier G J) (guards : Context) (equations : List Equation)
    (he : EqHolds G J K inverse ρ equations) (p : NativeEqualityCore.Proof) :
    PolynomialSafe equations p → ResultHolds G J K inverse ρ (NativeEqualityCore.infer guards equations p) := by
  induction p with
  | premise i =>
    intro _ e h
    exact he e (lookup_mem i equations e h)
  | ideal a b m =>
    intro hs e h
    simp only [NativeEqualityCore.infer] at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact ideal_check_sound G J K inverse ρ guards equations m a b hs he hc
    next => cases h
  | refl t =>
    intro _ e h
    cases Option.some.inj h
    rfl
  | symm p ih =>
    intro hs e h
    cases hp : NativeEqualityCore.infer guards equations p with
    | none => simp [NativeEqualityCore.infer, hp] at h
    | some a =>
      simp only [NativeEqualityCore.infer, hp, Option.map_some] at h
      cases Option.some.inj h
      exact (ih hs a hp).symm
  | trans p q ihp ihq => intro hs; exact join_sound G J K inverse ρ _ _ (ihp hs.1) (ihq hs.2)
  | neg p ih => intro hs; exact unary_sound G J K inverse ρ .neg Neg.neg (fun _ => rfl) _ (ih hs)
  | add p q ihp ihq => intro hs; exact binary_sound G J K inverse ρ .add (· + ·) (fun _ _ => rfl) _ _ (ihp hs.1) (ihq hs.2)
  | mul p q ihp ihq => intro hs; exact binary_sound G J K inverse ρ .mul (· * ·) (fun _ _ => rfl) _ _ (ihp hs.1) (ihq hs.2)
  | inv p ih => intro hs; exact unary_sound G J K inverse ρ .inv inverse (fun _ => rfl) _ (ih hs)
  | conj p ih => intro hs; exact unary_sound G J K inverse ρ .conj (star G J K) (fun _ => rfl) _ (ih hs)

theorem check_sound (ρ : Nat → Carrier G J) (guards : Context) (equations : List Equation)
    (p : NativeEqualityCore.Proof) (a b : Term) (he : EqHolds G J K inverse ρ equations)
    (hs : PolynomialSafe equations p) (h : NativeEqualityCore.check guards equations p a b = true) :
    E ρ a = E ρ b := infer_sound G J K inverse ρ guards equations he p hs (a,b) (of_decide_eq_true h)

end Concise.NativeScalarEqualityMeaning
