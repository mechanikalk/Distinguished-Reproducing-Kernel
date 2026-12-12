import Concise.NativeGeometryMeaning
import Mathlib.Tactic

/-! Complex semantics and soundness of the native guarded scalar calculus.
Every algebraic operation and binder is interpreted recursively. The proof is
uniform in syntax and valuation; it uses no pre-existing geometric identity. -/
noncomputable section
namespace Concise.NativeGeometrySemantics
open NativeGeometryCore

def evalAtom (ρ : Nat → ℂ) (a : Atom) : ℂ :=
  if a.starred then star (ρ a.index) else ρ a.index

def evalMonomial (ρ : Nat → ℂ) : Monomial → ℂ
  | [] => 1
  | a :: m => evalAtom ρ a * evalMonomial ρ m

def evalPolynomial (ρ : Nat → ℂ) : Polynomial → ℂ
  | [] => 0
  | (m,c) :: p => (c : ℂ) * evalMonomial ρ m + evalPolynomial ρ p

theorem evalAtom_star (ρ : Nat → ℂ) (a : Atom) :
    evalAtom ρ a.star = star (evalAtom ρ a) := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [Atom.star,evalAtom]

theorem eval_insertAtom (ρ : Nat → ℂ) (a : Atom) (m : Monomial) :
    evalMonomial ρ (insertAtom a m) = evalAtom ρ a * evalMonomial ρ m := by
  induction m with
  | nil => simp [insertAtom,evalMonomial]
  | cons b m ih =>
    simp only [insertAtom]
    split
    · rfl
    · simp only [evalMonomial,ih]; ring

theorem eval_monomialMul (ρ : Nat → ℂ) (m n : Monomial) :
    evalMonomial ρ (monomialMul m n) = evalMonomial ρ m * evalMonomial ρ n := by
  induction m with
  | nil => simp [monomialMul,evalMonomial]
  | cons a m ih => simp only [monomialMul,eval_insertAtom,ih,evalMonomial]; ring

theorem eval_monomialConj (ρ : Nat → ℂ) (m : Monomial) :
    evalMonomial ρ (monomialConj m) = star (evalMonomial ρ m) := by
  induction m with
  | nil => simp [monomialConj,evalMonomial]
  | cons a m ih => simp [monomialConj,eval_insertAtom,evalAtom_star,ih,evalMonomial]

theorem eval_insertCoeff (ρ : Nat → ℂ) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial ρ (insertCoeff m c p) =
      (c : ℂ) * evalMonomial ρ m + evalPolynomial ρ p := by
  induction p with
  | nil => by_cases hc : c = 0 <;> simp [insertCoeff,hc,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    by_cases hc : c = 0
    · simp [insertCoeff,hc,evalPolynomial]
    · by_cases hm : m = n
      · subst n
        by_cases hz : c + d = 0
        · have hzC : (c : ℂ) + (d : ℂ) = 0 := by exact_mod_cast hz
          simp only [insertCoeff,hc,if_false,hz,if_pos,evalPolynomial]
          linear_combination -(evalMonomial ρ m) * hzC
        · simp [insertCoeff,hc,hz,evalPolynomial,Int.cast_add]; ring
      · simp only [insertCoeff,hc,if_false,hm]
        split
        · simp only [evalPolynomial]
        · simp only [evalPolynomial,ih]; ring

theorem eval_polyAdd (ρ : Nat → ℂ) (p q : Polynomial) :
    evalPolynomial ρ (polyAdd p q) = evalPolynomial ρ p + evalPolynomial ρ q := by
  induction p with
  | nil => simp [polyAdd,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyAdd,eval_insertCoeff,ih,evalPolynomial]; ring

theorem eval_polyNeg (ρ : Nat → ℂ) (p : Polynomial) :
    evalPolynomial ρ (polyNeg p) = -evalPolynomial ρ p := by
  induction p with
  | nil => simp [polyNeg,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyNeg,evalPolynomial,ih,Int.cast_neg]; ring

theorem eval_polyScale (ρ : Nat → ℂ) (m : Monomial) (c : Int) (p : Polynomial) :
    evalPolynomial ρ (polyScale m c p) =
      (c : ℂ) * evalMonomial ρ m * evalPolynomial ρ p := by
  induction p with
  | nil => simp [polyScale,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨n,d⟩
    simp only [polyScale,eval_insertCoeff,eval_monomialMul,ih,evalPolynomial,Int.cast_mul]
    ring

theorem eval_polyMul (ρ : Nat → ℂ) (p q : Polynomial) :
    evalPolynomial ρ (polyMul p q) = evalPolynomial ρ p * evalPolynomial ρ q := by
  induction p with
  | nil => simp [polyMul,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp only [polyMul,eval_polyAdd,eval_polyScale,ih,evalPolynomial]; ring

theorem eval_polyConj (ρ : Nat → ℂ) (p : Polynomial) :
    evalPolynomial ρ (polyConj p) = star (evalPolynomial ρ p) := by
  induction p with
  | nil => simp [polyConj,evalPolynomial]
  | cons term p ih =>
    rcases term with ⟨m,c⟩
    simp [polyConj,eval_insertCoeff,eval_monomialConj,ih,evalPolynomial]

theorem context_append (ρ : Nat → ℂ) (Γ Δ : Context) :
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

/-- Denominator nonzero and exact value are proved together by syntax induction.
An inverse uses the truth of its explicit original-argument guard. -/
theorem normalize_sound (ρ : Nat → ℂ) (t : Term)
    (h : ContextHolds ρ (NativeGeometryCore.normalize t).guards) :
    evalPolynomial ρ (NativeGeometryCore.normalize t).den ≠ 0 ∧
      evalTerm ρ t = evalPolynomial ρ (NativeGeometryCore.normalize t).num /
        evalPolynomial ρ (NativeGeometryCore.normalize t).den := by
  induction t with
  | var i => simp [NativeGeometryCore.normalize,polyAtom,polyOne,evalTerm,evalPolynomial,evalMonomial,evalAtom]
  | zero => simp [NativeGeometryCore.normalize,polyZero,polyOne,evalTerm,evalPolynomial,evalMonomial]
  | one => simp [NativeGeometryCore.normalize,polyOne,evalTerm,evalPolynomial,evalMonomial]
  | neg a ih =>
    obtain ⟨hd,he⟩ := ih h
    exact ⟨hd,by simpa only [NativeGeometryCore.normalize,evalTerm,eval_polyNeg,neg_div] using congrArg Neg.neg he⟩
  | add a b iha ihb =>
    have hab : ContextHolds ρ ((NativeGeometryCore.normalize a).guards ++ (NativeGeometryCore.normalize b).guards) := by
      simpa only [NativeGeometryCore.normalize,rationalAdd_guards] using h
    obtain ⟨ha,hb⟩ := (context_append _ _ _).mp hab
    obtain ⟨hda,hea⟩ := iha ha
    obtain ⟨hdb,heb⟩ := ihb hb
    simp only [NativeGeometryCore.normalize,rationalAdd]
    split
    · rename_i heq
      refine ⟨hda,?_⟩
      simp only [evalTerm,hea,heb,← heq,eval_polyAdd,add_div]
    · refine ⟨?_,?_⟩
      · simpa only [eval_polyMul] using mul_ne_zero hda hdb
      · simp only [evalTerm,hea,heb,eval_polyAdd,eval_polyMul]
        field_simp [hda,hdb]
  | mul a b iha ihb =>
    obtain ⟨ha,hb⟩ := (context_append _ _ _).mp h
    obtain ⟨hda,hea⟩ := iha ha
    obtain ⟨hdb,heb⟩ := ihb hb
    exact ⟨by simpa only [NativeGeometryCore.normalize,rationalMul,eval_polyMul] using mul_ne_zero hda hdb,
      by simp only [NativeGeometryCore.normalize,rationalMul,evalTerm,hea,heb,eval_polyMul,div_mul_div_comm]⟩
  | inv a ih =>
    obtain ⟨ha,hself⟩ := (context_append ρ (NativeGeometryCore.normalize a).guards [a]).mp h
    obtain ⟨hd,he⟩ := ih ha
    have hn : evalPolynomial ρ (NativeGeometryCore.normalize a).num ≠ 0 := by
      intro hz
      have hne := hself a (by simp)
      exact hne (by rw [he,hz,zero_div])
    exact ⟨hn,by simp only [NativeGeometryCore.normalize,evalTerm,he,inv_div]⟩
  | conj a ih =>
    obtain ⟨hd,he⟩ := ih h
    exact ⟨by simpa only [NativeGeometryCore.normalize,eval_polyConj] using star_ne_zero.mpr hd,
      by simp only [NativeGeometryCore.normalize,evalTerm,he,eval_polyConj,star_div₀]⟩

theorem member_sound (ρ : Nat → ℂ) (Γ : Context) (hΓ : ContextHolds ρ Γ)
    (a : Term) (h : member a Γ = true) : evalTerm ρ a ≠ 0 := by
  induction Γ with
  | nil => simp [member] at h
  | cons b Γ ih =>
    simp only [member,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · subst b; exact hΓ a (by simp)
    · exact ih (fun t ht => hΓ t (List.mem_cons_of_mem _ ht)) h

theorem covers_sound (ρ : Nat → ℂ) (Γ Δ : Context) (hΓ : ContextHolds ρ Γ)
    (h : covers Γ Δ = true) : ContextHolds ρ Δ := by
  induction Δ with
  | nil => intro a ha; cases ha
  | cons a Δ ih =>
    simp only [covers,Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst b; exact member_sound ρ Γ hΓ a h.1
    · exact ih h.2 b hb

theorem checkEq_sound (ρ : Nat → ℂ) (Γ : Context) (a b : Term)
    (hΓ : ContextHolds ρ Γ) (h : checkEq Γ a b = true) : evalTerm ρ a = evalTerm ρ b := by
  simp only [checkEq,Bool.and_eq_true,decide_eq_true_eq] at h
  have hg := covers_sound ρ Γ _ hΓ h.1
  obtain ⟨ha,hb⟩ := (context_append _ _ _).mp hg
  obtain ⟨hda,hea⟩ := normalize_sound ρ a ha
  obtain ⟨hdb,heb⟩ := normalize_sound ρ b hb
  have hc := congrArg (evalPolynomial ρ) h.2
  rw [eval_polyMul,eval_polyMul] at hc
  rw [hea,heb]
  exact (div_eq_div_iff hda hdb).2 hc

theorem evalTerm_update_of_not_occurs (ρ : Nat → ℂ) (i : Nat) (c : ℂ) (t : Term)
    (h : occurs i t = false) : evalTerm (Function.update ρ i c) t = evalTerm ρ t := by
  induction t with
  | var j =>
    have hij : j ≠ i := by
      intro he; subst j; simp [occurs] at h
    exact Function.update_of_ne hij _ _
  | zero => rfl
  | one => rfl
  | neg a ih => exact congrArg Neg.neg (ih h)
  | inv a ih => exact congrArg Inv.inv (ih h)
  | conj a ih => exact congrArg star (ih h)
  | add a b iha ihb =>
    simp only [occurs,Bool.or_eq_false_iff] at h
    exact congrArg₂ HAdd.hAdd (iha h.1) (ihb h.2)
  | mul a b iha ihb =>
    simp only [occurs,Bool.or_eq_false_iff] at h
    exact congrArg₂ HMul.hMul (iha h.1) (ihb h.2)

theorem independent_sound (ρ : Nat → ℂ) (Γ : Context) (i : Nat) (c : ℂ)
    (hΓ : ContextHolds ρ Γ) (h : independent i Γ = true) :
    ContextHolds (Function.update ρ i c) Γ := by
  induction Γ with
  | nil => intro a ha; cases ha
  | cons a Γ ih =>
    simp only [independent,Bool.and_eq_true] at h
    have hfree : occurs i a = false := by cases he : occurs i a <;> simp_all
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst b
      rw [evalTerm_update_of_not_occurs ρ i c a hfree]
      exact hΓ a (by simp)
    · exact ih (fun t ht => hΓ t (List.mem_cons_of_mem _ ht)) h.2 b hb

theorem nonzeroPremises_sound (ρ : Nat → ℂ) (f : Formula) (Γ : Context)
    (h : nonzeroPremises f = some Γ) (hf : evalFormula ρ f) : ContextHolds ρ Γ := by
  induction f generalizing Γ with
  | nonzero a =>
    cases h
    intro b hb
    have hb : b = a := by simpa only [List.mem_singleton] using hb
    subst b; exact hf
  | conj a b iha ihb =>
    cases ha : nonzeroPremises a with
    | none => simp [nonzeroPremises,ha] at h
    | some Δ =>
      cases hb : nonzeroPremises b with
      | none => simp [nonzeroPremises,ha,hb] at h
      | some Θ =>
        simp only [nonzeroPremises,ha,hb] at h
        change some (Δ ++ Θ) = some Γ at h
        cases h
        exact (context_append _ _ _).mpr ⟨iha _ ha hf.1,ihb _ hb hf.2⟩
  | eq a b => simp [nonzeroPremises] at h
  | imp a b iha ihb => simp [nonzeroPremises] at h
  | all i body ih => simp [nonzeroPremises] at h

/-- Soundness covers arbitrary accepted syntax, including every binder and its
capture check. Nonzero premises are obtained from the interpreted antecedent. -/
theorem checkFormula_sound (Γ : Context) (f : Formula)
    (h : checkFormula Γ f = true) (ρ : Nat → ℂ) (hΓ : ContextHolds ρ Γ) :
    evalFormula ρ f := by
  induction f generalizing Γ ρ with
  | eq a b => exact checkEq_sound ρ Γ a b hΓ h
  | nonzero a => exact member_sound ρ Γ hΓ a h
  | conj a b iha ihb =>
    simp only [checkFormula,Bool.and_eq_true] at h
    exact ⟨iha _ h.1 _ hΓ,ihb _ h.2 _ hΓ⟩
  | imp a b iha ihb =>
    cases hp : nonzeroPremises a with
    | none => simp [checkFormula,hp] at h
    | some Δ =>
      simp only [checkFormula,hp] at h
      intro ha
      exact ihb _ h _ ((context_append _ _ _).mpr ⟨nonzeroPremises_sound ρ a Δ hp ha,hΓ⟩)
  | all i body ih =>
    simp only [checkFormula,Bool.and_eq_true] at h
    intro c
    exact ih Γ h.2 _ (independent_sound ρ Γ i c hΓ h.1)

/-- Any checker-accepted proof establishes the whole scalar formula. -/
theorem check_sound (p : Proof) (f : Formula) (h : check p f = true) : Holds f := by
  cases p with
  | normalize g =>
    simp only [check,decide_eq_true_eq,infer] at h
    split at h
    · rename_i hg
      cases h
      intro ρ
      exact checkFormula_sound [] _ hg ρ (by intro t ht; cases ht)
    · cases h

end Concise.NativeGeometrySemantics
