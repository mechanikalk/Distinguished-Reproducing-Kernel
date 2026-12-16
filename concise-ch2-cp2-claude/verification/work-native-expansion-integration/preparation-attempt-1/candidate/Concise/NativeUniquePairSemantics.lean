import Concise.NativeUniquePairCore
import Concise.NativeIdealSemantics

/-! Meaning and uniform soundness of the encoded guarded unique-pair problem.
Existence and uniqueness are interpreted from its equation syntax, and every
listed parameter quantifies over all complex scalars. The complex scalar and
Lean foundations used by this interpretation remain explicit dependencies. -/
noncomputable section
namespace Concise.NativeUniquePairSemantics
open NativeGeometryCore NativeGeometrySemantics NativeIdealCore NativeIdealSemantics
open NativeUniquePairCore

/-- Assign the two existential coordinates simultaneously as a pair. -/
def assignPair (ρ : Nat → ℂ) (i j : Nat) (z : ℂ × ℂ) : Nat → ℂ :=
  Function.update (Function.update ρ i z.1) j z.2

def evalMatrix (p : Problem) (ρ : Nat → ℂ) : Prop :=
  ContextHolds ρ p.guards ∧ EqHolds ρ p.premises →
    ∃! z : ℂ × ℂ, EqHolds (assignPair ρ p.leftIndex p.rightIndex z) p.equations

def allParameters : List Nat → ((Nat → ℂ) → Prop) → (Nat → ℂ) → Prop
  | [], body, ρ => body ρ
  | i :: is, body, ρ => ∀ x : ℂ, allParameters is body (Function.update ρ i x)

def evalProblem (p : Problem) (ρ : Nat → ℂ) : Prop :=
  allParameters p.parameters (evalMatrix p) ρ

def HoldsProblem (p : Problem) : Prop := ∀ ρ : Nat → ℂ, evalProblem p ρ

theorem eval_substitute (ρ : Nat → ℂ) (i j : Nat) (left right t : Term)
    (hij : i ≠ j) :
    evalTerm ρ (substitute i j left right t) =
      evalTerm (assignPair ρ i j (evalTerm ρ left, evalTerm ρ right)) t := by
  induction t with
  | var k =>
      by_cases hi : k = i
      · subst k
        simp [substitute, evalTerm, assignPair, hij]
      · by_cases hj : k = j
        · subst k
          simp [substitute, evalTerm, assignPair, hi]
        · simp [substitute, evalTerm, assignPair, hi, hj]
  | zero => rfl
  | one => rfl
  | neg a ih => exact congrArg Neg.neg ih
  | add a b iha ihb => exact congrArg₂ HAdd.hAdd iha ihb
  | mul a b iha ihb => exact congrArg₂ HMul.hMul iha ihb
  | inv a ih => exact congrArg Inv.inv ih
  | conj a ih => exact congrArg star ih

theorem independent_not_occurs (i : Nat) (ts : List Term) (t : Term)
    (h : independent i ts = true) (ht : t ∈ ts) : occurs i t = false := by
  induction ts with
  | nil => cases ht
  | cons a ts ih =>
      simp only [independent, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with ht | ht
      · subst t
        cases he : occurs i a <;> simp_all
      · exact ih h.2 ht

theorem eval_assign_of_free (ρ : Nat → ℂ) (i j : Nat) (z : ℂ × ℂ) (t : Term)
    (hi : occurs i t = false) (hj : occurs j t = false) :
    evalTerm (assignPair ρ i j z) t = evalTerm ρ t := by
  unfold assignPair
  rw [evalTerm_update_of_not_occurs _ j z.2 t hj,
    evalTerm_update_of_not_occurs ρ i z.1 t hi]

theorem equationTerms_mem (e : Equation) (es : List Equation) (h : e ∈ es) :
    e.1 ∈ equationTerms es ∧ e.2 ∈ equationTerms es := by
  induction es with
  | nil => cases h
  | cons a es ih =>
      rcases List.mem_cons.mp h with h | h
      · subst e
        simp [equationTerms]
      · obtain ⟨hl, hr⟩ := ih h
        exact ⟨by simp [equationTerms, hl], by simp [equationTerms, hr]⟩

/-- Acceptance proves every substituted equation under the original premises. -/
theorem checkExistence_sound (p : Problem) (c : Certificate) (ρ : Nat → ℂ)
    (hij : p.leftIndex ≠ p.rightIndex) (hg : ContextHolds ρ p.guards)
    (hp : EqHolds ρ p.premises) (es : List Equation) (certs : List (List Term))
    (h : checkExistence p c es certs = true) :
    EqHolds (assignPair ρ p.leftIndex p.rightIndex
      (evalTerm ρ c.leftWitness, evalTerm ρ c.rightWitness)) es := by
  induction es generalizing certs with
  | nil => exact eqHolds_nil _
  | cons e es ih =>
      cases certs with
      | nil => simp [checkExistence] at h
      | cons m ms =>
          simp only [checkExistence, Bool.and_eq_true] at h
          apply (eqHolds_cons _ e es).2
          constructor
          · have he := NativeIdealSemantics.check_sound ρ p.guards p.premises m
              (substitute p.leftIndex p.rightIndex c.leftWitness c.rightWitness e.1)
              (substitute p.leftIndex p.rightIndex c.leftWitness c.rightWitness e.2)
              hg hp h.1
            simpa only [eval_substitute ρ p.leftIndex p.rightIndex _ _ _ hij] using he
          · exact ih ms h.2

/-- The decoded certificate proves existence and uniqueness, not merely an
externally supplied existence implication. -/
theorem check_matrix_sound (c : Certificate) (p : Problem)
    (h : NativeUniquePairCore.check c p = true) (ρ : Nat → ℂ) : evalMatrix p ρ := by
  simp only [NativeUniquePairCore.check, Bool.and_eq_true] at h
  obtain ⟨hscope, hexistence, hleft, hright⟩ := h
  simp only [wellScoped, Bool.and_eq_true, decide_eq_true_eq] at hscope
  obtain ⟨hij, _hparameters, hfreeLeft, hfreeRight⟩ := hscope
  have freeEval (t : Term) (ht : t ∈ scopeTerms p c) (z : ℂ × ℂ) :
      evalTerm (assignPair ρ p.leftIndex p.rightIndex z) t = evalTerm ρ t :=
    eval_assign_of_free ρ p.leftIndex p.rightIndex z t
      (independent_not_occurs _ _ _ hfreeLeft ht)
      (independent_not_occurs _ _ _ hfreeRight ht)
  rintro ⟨hg, hp⟩
  refine ⟨(evalTerm ρ c.leftWitness, evalTerm ρ c.rightWitness),
    checkExistence_sound p c ρ hij hg hp p.equations c.existence hexistence, ?_⟩
  intro z hz
  have hgz : ContextHolds (assignPair ρ p.leftIndex p.rightIndex z) p.guards := by
    intro t ht
    rw [freeEval t (by simp [scopeTerms, ht]) z]
    exact hg t ht
  have hpz : EqHolds (assignPair ρ p.leftIndex p.rightIndex z) p.premises := by
    intro e he
    obtain ⟨hl, hr⟩ := equationTerms_mem e p.premises he
    rw [freeEval e.1 (by simp [scopeTerms, hl]) z,
      freeEval e.2 (by simp [scopeTerms, hr]) z]
    exact hp e he
  have hall := (eqHolds_append _ p.premises p.equations).2 ⟨hpz, hz⟩
  have hl := NativeIdealSemantics.check_sound _ p.guards (p.premises ++ p.equations)
    c.uniqueLeft (.var p.leftIndex) c.leftWitness hgz hall hleft
  have hr := NativeIdealSemantics.check_sound _ p.guards (p.premises ++ p.equations)
    c.uniqueRight (.var p.rightIndex) c.rightWitness hgz hall hright
  rw [freeEval c.leftWitness (by simp [scopeTerms]) z] at hl
  rw [freeEval c.rightWitness (by simp [scopeTerms]) z] at hr
  apply Prod.ext
  · simpa [evalTerm, assignPair, hij] using hl
  · simpa [evalTerm, assignPair] using hr

theorem allParameters_of_forall (indices : List Nat) (body : (Nat → ℂ) → Prop)
    (h : ∀ ρ, body ρ) : ∀ ρ, allParameters indices body ρ := by
  induction indices with
  | nil => exact h
  | cons i is ih => intro ρ x; exact ih (Function.update ρ i x)

/-- Full soundness includes all listed universal parameters and the guarded
existential-unique pair binder in the encoded problem. -/
theorem check_sound (c : Certificate) (p : Problem)
    (h : NativeUniquePairCore.check c p = true) : HoldsProblem p := by
  exact allParameters_of_forall p.parameters (evalMatrix p) (check_matrix_sound c p h)

end Concise.NativeUniquePairSemantics
