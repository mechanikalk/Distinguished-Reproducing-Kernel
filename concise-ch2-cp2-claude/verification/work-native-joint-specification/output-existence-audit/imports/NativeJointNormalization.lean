import NativeJointReduction

/-! Fuel-bounded computational normalization. Insufficient fuel only leaves
redexes unreduced; every returned term/formula has exactly its original meaning.
There is no algebraic simplification or claim of normalization completeness. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointNormalization
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointReduction

def mapChildren (f : ∀ {Γ a}, TypedTerm Γ a → TypedTerm Γ a) : TypedTerm Γ a → TypedTerm Γ a
  | .bound v => .bound v
  | .zero => .zero
  | .one => .one
  | .boolean b => .boolean b
  | .neg t => .neg (f t)
  | .add s t => .add (f s) (f t)
  | .mul s t => .mul (f s) (f t)
  | .inv t => .inv (f t)
  | .star t => .star (f t)
  | .pair s t => .pair (f s) (f t)
  | .fst t => .fst (f t)
  | .snd t => .snd (f t)
  | .lam t => .lam (f t)
  | .app s t => .app (f s) (f t)
  | .nil => .nil
  | .cons s t => .cons (f s) (f t)
  | .map xs body => .map (f xs) (f body)
  | .sum xs body => .sum (f xs) (f body)
  | .ite b s t => .ite (f b) (f s) (f t)

theorem mapChildren_sound (ops : ScalarOps Scalar)
    (f : ∀ {Γ a}, TypedTerm Γ a → TypedTerm Γ a)
    (hf : ∀ {Γ a} (t : TypedTerm Γ a) (ρ : Env Scalar Index Γ), evalTerm ops (f t) ρ = evalTerm ops t ρ)
    (t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalTerm ops (mapChildren f t) ρ = evalTerm ops t ρ := by
  cases t with
  | bound v => rfl
  | zero => rfl
  | one => rfl
  | boolean b => rfl
  | neg t => exact congrArg ops.neg (hf t ρ)
  | add s t => exact congrArgTwo ops.add (hf s ρ) (hf t ρ)
  | mul s t => exact congrArgTwo ops.mul (hf s ρ) (hf t ρ)
  | inv t => exact congrArg ops.inv (hf t ρ)
  | star t => exact congrArg ops.star (hf t ρ)
  | pair s t => exact congrArgTwo Prod.mk (hf s ρ) (hf t ρ)
  | fst t => exact congrArg Prod.fst (hf t ρ)
  | snd t => exact congrArg Prod.snd (hf t ρ)
  | lam t => exact funext (fun x => hf t (.cons x ρ))
  | app s t => exact congrArgTwo (fun f x => f x) (hf s ρ) (hf t ρ)
  | nil => rfl
  | cons s t => exact congrArgTwo List.cons (hf s ρ) (hf t ρ)
  | map xs body =>
    simp only [mapChildren, evalTerm, hf xs ρ]
    have hb := funext (fun x => hf body (.cons x ρ))
    rw [hb]
  | sum xs body =>
    simp only [mapChildren, evalTerm, hf xs ρ]
    simp only [hf body]
  | ite b s t => simp only [mapChildren, evalTerm, hf b ρ, hf s ρ, hf t ρ]

def normalize (fuel : Nat) {Γ a} (t : TypedTerm Γ a) : TypedTerm Γ a :=
  match fuel with
  | 0 => t
  | n + 1 => reduce (mapChildren (fun t => normalize n t) t)

theorem normalize_sound (ops : ScalarOps Scalar) (fuel : Nat) (t : TypedTerm Γ a)
    (ρ : Env Scalar Index Γ) : evalTerm ops (normalize fuel t) ρ = evalTerm ops t ρ := by
  induction fuel generalizing Γ a with
  | zero => rfl
  | succ n ih =>
    exact (reduce_sound ops _ ρ).trans
      (mapChildren_sound ops (fun t => normalize n t) (fun t ρ => ih t ρ) t ρ)

def normalizeIter (passes depth : Nat) (t : TypedTerm Γ a) : TypedTerm Γ a :=
  match passes with
  | 0 => t
  | n + 1 => normalize depth (normalizeIter n depth t)

theorem normalizeIter_sound (ops : ScalarOps Scalar) (passes depth : Nat)
    (t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalTerm ops (normalizeIter passes depth t) ρ = evalTerm ops t ρ := by
  induction passes with
  | zero => rfl
  | succ n ih => exact (normalize_sound ops depth _ ρ).trans ih

def normalizeFormula (passes depth : Nat) : TypedFormula Γ → TypedFormula Γ
  | .truth => .truth
  | .falsity => .falsity
  | .eq s t => .eq (normalizeIter passes depth s) (normalizeIter passes depth t)
  | .conj p q => .conj (normalizeFormula passes depth p) (normalizeFormula passes depth q)
  | .imp p q => .imp (normalizeFormula passes depth p) (normalizeFormula passes depth q)
  | .all a p => .all a (normalizeFormula passes depth p)
  | .ex a p => .ex a (normalizeFormula passes depth p)

theorem normalizeFormula_sound (ops : ScalarOps Scalar) (passes depth : Nat)
    (p : TypedFormula Γ) (ρ : Env Scalar Index Γ) :
    evalFormula ops (normalizeFormula passes depth p) ρ ↔ evalFormula ops p ρ := by
  induction p with
  | truth => exact Iff.rfl
  | falsity => exact Iff.rfl
  | eq s t => simp only [normalizeFormula, evalFormula, normalizeIter_sound]
  | conj p q ip iq => exact and_congr (ip ρ) (iq ρ)
  | imp p q ip iq => exact imp_congr (ip ρ) (iq ρ)
  | all a p ih => exact forall_congr' (fun x => ih (.cons x ρ))
  | ex a p ih => exact exists_congr (fun x => ih (.cons x ρ))

end Concise.NativeJointNormalization
