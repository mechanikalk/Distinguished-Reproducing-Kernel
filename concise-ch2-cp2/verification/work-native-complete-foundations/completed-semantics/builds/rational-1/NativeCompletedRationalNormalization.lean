import NativeCompletedPolynomialMeaning

/-! Soundness of the unchanged guarded rational normalizer in the constructed
Cauchy quotient field. Only actual nonzero premises from the existing guard
context are used. No complex interpretation or inverse law is a hypothesis. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedRationalNormalization
open NativeGeometryCore NativeCompletedScalarAlgebra NativeCompletedPolynomialMeaning
open Lean.Grind.Semiring Lean.Grind.Ring Lean.Grind.AddCommGroup

abbrev E := NativeCompletedPolynomialMeaning.evalTerm NativeCompletedScalarAlgebra.inverse

def ContextHolds (ρ : Nat → Carrier) (guards : Context) : Prop :=
  ∀ t ∈ guards, E ρ t ≠ 0

theorem context_append (ρ : Nat → Carrier) (Γ Δ : Context) :
    ContextHolds ρ (Γ ++ Δ) ↔ ContextHolds ρ Γ ∧ ContextHolds ρ Δ := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha),
      fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨hΓ,hΔ⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hΓ a ha
    · exact hΔ a ha

theorem rationalAdd_guards (p q : RationalNF) :
    (rationalAdd p q).guards = p.guards ++ q.guards := by
  unfold rationalAdd; split <;> rfl

theorem mul_nonzero {a b : Carrier} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  exact (NativeCompletedScalarAlgebra.mul_eq_zero_iff a b).mp h |>.elim ha hb

theorem star_nonzero {a : Carrier} (ha : a ≠ 0) : star a ≠ 0 := by
  intro h
  have hh := congrArg star h
  rw [star_involutive,star_zero] at hh
  exact ha hh

/-- Cross-multiplied meaning and a nonzero denominator are established together. -/
theorem normalize_cross (ρ : Nat → Carrier) (t : Term)
    (h : ContextHolds ρ (normalize t).guards) :
    evalPolynomial ρ (normalize t).den ≠ 0 ∧
      E ρ t * evalPolynomial ρ (normalize t).den = evalPolynomial ρ (normalize t).num := by
  induction t with
  | var i =>
    simp only [normalize,eval_polyOne,polyAtom,evalPolynomial,evalMonomial,evalAtom,E,evalTerm,
      Bool.false_eq_true,if_false,intCast_one,mul_one,one_mul,add_zero]
    exact ⟨fun hz => NativeCompletedScalarAlgebra.zero_ne_one hz.symm,by trivial⟩
  | zero =>
    change evalPolynomial ρ polyOne ≠ 0 ∧ 0 * evalPolynomial ρ polyOne = 0
    rw [eval_polyOne,zero_mul]
    exact ⟨fun hz => NativeCompletedScalarAlgebra.zero_ne_one hz.symm,rfl⟩
  | one =>
    change evalPolynomial ρ polyOne ≠ 0 ∧ 1 * evalPolynomial ρ polyOne = evalPolynomial ρ polyOne
    rw [eval_polyOne,one_mul]
    exact ⟨fun hz => NativeCompletedScalarAlgebra.zero_ne_one hz.symm,rfl⟩
  | neg a ih =>
    obtain ⟨hd,he⟩ := ih h
    refine ⟨hd,?_⟩
    change -E ρ a * evalPolynomial ρ (normalize a).den = evalPolynomial ρ (polyNeg (normalize a).num)
    rw [eval_polyNeg]
    grind
  | add a b iha ihb =>
    have hab : ContextHolds ρ ((normalize a).guards ++ (normalize b).guards) := by
      simpa only [normalize,rationalAdd_guards] using h
    obtain ⟨ha,hb⟩ := (context_append _ _ _).mp hab
    obtain ⟨hda,hea⟩ := iha ha
    obtain ⟨hdb,heb⟩ := ihb hb
    simp only [normalize,rationalAdd]
    split
    · rename_i heq
      refine ⟨hda,?_⟩
      simp only [E,evalTerm,eval_polyAdd]
      rw [← heq] at heb
      grind
    · refine ⟨?_,?_⟩
      · rw [eval_polyMul]; exact mul_nonzero hda hdb
      · simp only [E,evalTerm,eval_polyAdd,eval_polyMul]
        grind
  | mul a b iha ihb =>
    obtain ⟨ha,hb⟩ := (context_append _ _ _).mp h
    obtain ⟨hda,hea⟩ := iha ha
    obtain ⟨hdb,heb⟩ := ihb hb
    change evalPolynomial ρ (polyMul (normalize a).den (normalize b).den) ≠ 0 ∧ _
    rw [eval_polyMul]
    refine ⟨mul_nonzero hda hdb,?_⟩
    change (E ρ a * E ρ b) * evalPolynomial ρ (polyMul (normalize a).den (normalize b).den) = evalPolynomial ρ (polyMul (normalize a).num (normalize b).num)
    rw [eval_polyMul,eval_polyMul]
    grind
  | inv a ih =>
    obtain ⟨ha,hself⟩ := (context_append ρ (normalize a).guards [a]).mp h
    obtain ⟨hd,he⟩ := ih ha
    have hnz := hself a (List.Mem.head [])
    have hn : evalPolynomial ρ (normalize a).num ≠ 0 := by
      rw [← he]
      exact mul_nonzero hnz hd
    refine ⟨hn,?_⟩
    change (E ρ a)⁻¹ * evalPolynomial ρ (normalize a).num = evalPolynomial ρ (normalize a).den
    rw [← he,← mul_assoc,Lean.Grind.Field.inv_mul_cancel hnz,one_mul]
  | conj a ih =>
    obtain ⟨hd,he⟩ := ih h
    refine ⟨?_,?_⟩
    · change evalPolynomial ρ (polyConj (normalize a).den) ≠ 0
      rw [eval_polyConj]; exact star_nonzero hd
    · change star (E ρ a) * evalPolynomial ρ (polyConj (normalize a).den) = evalPolynomial ρ (polyConj (normalize a).num)
      rw [eval_polyConj,eval_polyConj,← star_mul,he]

theorem normalize_sound (ρ : Nat → Carrier) (t : Term)
    (h : ContextHolds ρ (normalize t).guards) :
    evalPolynomial ρ (normalize t).den ≠ 0 ∧
      E ρ t = evalPolynomial ρ (normalize t).num / evalPolynomial ρ (normalize t).den := by
  obtain ⟨hd,he⟩ := normalize_cross ρ t h
  refine ⟨hd,?_⟩
  rw [← he,Lean.Grind.Field.div_eq_mul_inv,mul_assoc,Lean.Grind.Field.mul_inv_cancel hd,mul_one]

theorem member_sound (ρ : Nat → Carrier) (Γ : Context) (hΓ : ContextHolds ρ Γ)
    (a : Term) (h : member a Γ = true) : E ρ a ≠ 0 := by
  induction Γ with
  | nil => simp [member] at h
  | cons b Γ ih =>
    simp only [member,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · subst b; exact hΓ a (List.Mem.head _)
    · exact ih (fun t ht => hΓ t (List.mem_cons_of_mem _ ht)) h

theorem covers_sound (ρ : Nat → Carrier) (Γ Δ : Context) (hΓ : ContextHolds ρ Γ)
    (h : covers Γ Δ = true) : ContextHolds ρ Δ := by
  induction Δ with
  | nil => intro a ha; cases ha
  | cons a Δ ih =>
    simp only [covers,Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst b; exact member_sound ρ Γ hΓ a h.1
    · exact ih h.2 b hb

/-- Full existing guarded checker soundness, with no inverse-free restriction. -/
theorem checkEq_sound (ρ : Nat → Carrier) (Γ : Context) (a b : Term)
    (hΓ : ContextHolds ρ Γ) (h : checkEq Γ a b = true) : E ρ a = E ρ b := by
  simp only [checkEq,Bool.and_eq_true,decide_eq_true_eq] at h
  have hg := covers_sound ρ Γ _ hΓ h.1
  obtain ⟨ha,hb⟩ := (context_append _ _ _).mp hg
  obtain ⟨hda,hea⟩ := normalize_cross ρ a ha
  obtain ⟨hdb,heb⟩ := normalize_cross ρ b hb
  have hc := congrArg (evalPolynomial ρ) h.2
  rw [eval_polyMul,eval_polyMul] at hc
  have hc' : (E ρ a - E ρ b) * (evalPolynomial ρ (normalize a).den * evalPolynomial ρ (normalize b).den) = 0 := by grind
  have hz := (NativeCompletedScalarAlgebra.mul_eq_zero_iff _ _).mp hc'
  cases hz with
  | inl hz => grind
  | inr hz => exact False.elim (mul_nonzero hda hdb hz)

end Concise.NativeCompletedRationalNormalization
