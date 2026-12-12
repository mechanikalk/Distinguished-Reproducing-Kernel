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


end Concise.NativeScalarGuardFreeMeaning
