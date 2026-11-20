import Drk.Papers.Logicality.ProofCheckTrace
import Drk.Papers.Logicality.ClosedEvaluationTrace
import Drk.Papers.Logicality.EquationSubstitutionTrace

/-! One uniform arithmetic formula for successful executions of the current
recursive raw-code proof checker. The finite beta table uses zero for skipped
rows and conclusion-code-plus-one for accepted rows. Every used child row is
strictly smaller in the EXISTING proof coding. Closed calculations and arbitrary
term instantiation call their expanded arithmetic trace formulas. There are no
checker, substitution, execution or truth atoms in the formula language. This
represents the equational checker graph; a quantified proof calculus and the
logical diagonal fixed point remain separate obligations. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Quantify exactly the initial finite block of registers. -/
def existsBelow : ℕ → NFormula → NFormula
  | 0, body => body
  | n + 1, body => .existsReg n (existsBelow n body)

theorem number_existsBelow (ρ : ℕ → ℕ) (n : ℕ) (body : NFormula) :
    numberFormula ρ (existsBelow n body) ↔
      ∃ σ, (∀ i, n ≤ i → σ i = ρ i) ∧ numberFormula σ body := by
  induction n generalizing ρ with
  | zero =>
    constructor
    · intro h; exact ⟨ρ, fun _ _ => rfl, h⟩
    · rintro ⟨σ, hσ, h⟩
      have heq : σ = ρ := funext fun i => hσ i (Nat.zero_le _)
      simpa only [existsBelow, heq] using h
  | succ n ih =>
    simp only [existsBelow, numberFormula, ih]
    constructor
    · rintro ⟨x, σ, hσ, h⟩
      refine ⟨σ, ?_, h⟩
      intro i hi
      rw [hσ i (by omega), Function.update_of_ne (by omega : i ≠ n)]
    · rintro ⟨σ, hσ, h⟩
      refine ⟨σ n, σ, ?_, h⟩
      intro i hi
      by_cases he : i = n
      · subst i; simp only [Function.update_self]
      · rw [Function.update_of_ne he]
        exact hσ i (by omega)

/-- A call to the closed-evaluation graph, copying its arguments before the
callee binds its local registers. Input/result registers must lie above 1. -/
def proofClosedCall (input result : ℕ) : NFormula :=
  .existsReg 0 (.conj (.equal (.ref 0) (.ref input))
    (.existsReg 1 (.conj (.equal (.ref 1) (.ref result)) closedEvaluationFormula)))

theorem number_proofClosedCall (ρ : ℕ → ℕ) (input result : ℕ)
    (hi : 2 ≤ input) (hr : 2 ≤ result) :
    numberFormula ρ (proofClosedCall input result) ↔
      ρ result = closedEvaluationCode (ρ input) := by
  simp only [proofClosedCall, numberFormula, number_closedEvaluationFormula, evalNumber]
  simp [show input ≠ 0 by omega,
    show result ≠ 0 by omega, show result ≠ 1 by omega]

/-- General equation-substitution trace call for an instantiation row. Its four
arguments are copied before invoking the callee; no substitution atom is used. -/
def proofSubstitutionCall : NFormula :=
  .existsReg 18 (.conj (.equal (.ref 18) (.ref 1))
    (.existsReg 19 (.conj (.equal (.ref 19) (.ref 3))
      (.existsReg 0 (.conj (.equal (.ref 0) (.ref 4))
        (.existsReg 1 (.conj (.equal (.ref 1) (.ref 5))
          (.existsReg 2 (.conj (.equal (.ref 2) (.ref 19))
            (.existsReg 3 (.conj (.equal (.ref 3) (.ref 18))
              equationSubstitutionTraceFormula)))))))))))

theorem number_proofSubstitutionCall (ρ : ℕ → ℕ) :
    numberFormula ρ proofSubstitutionCall ↔
      ρ 1 = equationSubstitutionValue (ρ 4) (ρ 5) (ρ 3) := by
  simp only [proofSubstitutionCall, numberFormula,
    number_equationSubstitutionTraceFormula, evalNumber]
  simp

/-- Child lookups demand positive, exactly matching conclusion codes. -/
def leftProofChildFormula : NFormula :=
  betaFormula (.ref 15) (.ref 2) (.plus (.ref 3) (.lit 1))

def rightProofChildFormula : NFormula :=
  betaFormula (.ref 15) (.ref 4) (.plus (.ref 5) (.lit 1))

theorem number_leftProofChildFormula (ρ : ℕ → ℕ) :
    numberFormula ρ leftProofChildFormula ↔ Nat.beta (ρ 15) (ρ 2) = ρ 3 + 1 := by
  simp only [leftProofChildFormula, number_betaFormula, evalNumber, eq_comm]

theorem number_rightProofChildFormula (ρ : ℕ → ℕ) :
    numberFormula ρ rightProofChildFormula ↔ Nat.beta (ρ 15) (ρ 4) = ρ 5 + 1 := by
  simp only [rightProofChildFormula, number_betaFormula, evalNumber, eq_comm]

/-- Expanded disjunction of all EIGHT actual inference rules. Substitution and
closed arithmetic are linked to their already-proved uniform trace formulas. -/
def proofRuleFormula : NFormula :=
  .disj reflexivityFormula
    (.disj
      (.conj closedProofRowFormula
        (.conj (proofClosedCall 6 8)
          (.conj (proofClosedCall 7 9) (lessFormula (.lit 0) (.ref 8)))))
      (.disj
        (.conj symmetryRowFormula leftProofChildFormula)
        (.disj
          (.conj transitivityRowFormula (.conj leftProofChildFormula rightProofChildFormula))
          (.disj
            (.conj (congruenceRowFormula 2 4) (.conj leftProofChildFormula rightProofChildFormula))
            (.disj
              (.conj (congruenceRowFormula 3 5) (.conj leftProofChildFormula rightProofChildFormula))
              (.disj
                (.conj instantiationRowFormula (.conj leftProofChildFormula proofSubstitutionCall))
                addCommRowFormula))))))

/-- Strict descent for every binary proof row, using the actual Nat.pair code. -/
theorem binaryProofRow_children_lt (ρ : ℕ → ℕ) (tag : ℕ) (ht : 0 < tag)
    (h : numberFormula ρ (binaryProofRowFormula tag)) :
    ρ 2 < ρ 0 ∧ ρ 4 < ρ 0 := by
  obtain ⟨hp, hc⟩ := (number_binaryProofRowFormula ρ tag).1 h
  have hl := Nat.left_le_pair (ρ 2) (ρ 4)
  have hr := Nat.right_le_pair (ρ 2) (ρ 4)
  omega

/-- Every expanded successful rule is accepted by the current checker once its
strictly smaller positive table entries are accepted. This is the induction
step, not an assumed checker-soundness field. -/
theorem proofRuleFormula_checked (ρ : ℕ → ℕ)
    (h : numberFormula ρ proofRuleFormula)
    (ih : ∀ c, c < ρ 0 → ∀ e, Nat.beta (ρ 15) c = e + 1 →
      checkArithmeticProof c e = true) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  simp only [proofRuleFormula, numberFormula] at h
  rcases h with h | ⟨hr, hl, hh, hpos⟩ | ⟨hr, hc⟩ | ⟨hr, hl, hh⟩ |
    ⟨hr, hl, hh⟩ | ⟨hr, hl, hh⟩ | ⟨hr, hc, hs⟩ | h
  · exact ((reflexivityFormula_iff_check ρ).1 h).1
  · have hl' := (number_proofClosedCall ρ 6 8 (by decide) (by decide)).1 hl
    have hr' := (number_proofClosedCall ρ 7 9 (by decide) (by decide)).1 hh
    have hp : 0 < ρ 8 := (number_lessFormula ρ (.lit 0) (.ref 8)).1 hpos
    obtain ⟨_, _, heq⟩ := (number_closedProofRowFormula ρ).1 hr
    obtain ⟨a, ha⟩ := encodeATerm_surjective (ρ 6)
    obtain ⟨b, hb⟩ := encodeATerm_surjective (ρ 7)
    rw [← ha, closedEvaluationCode_encode] at hl'
    rw [← hb, closedEvaluationCode_encode] at hr'
    cases hx : closedValue a with
    | none => simp only [hx, closedResultCode] at hl'; omega
    | some x =>
      cases hy : closedValue b with
      | none => simp only [hy, closedResultCode] at hr'; omega
      | some y =>
        have hxy : x = y := by simp only [hx, hy, closedResultCode] at hl' hr'; omega
        have htrace : checkClosed (a, b) = true := by simp [checkClosed, hx, hy, hxy]
        obtain ⟨hpcode, hecode, _⟩ := (number_closedProofRowFormula ρ).1 hr
        have he : ρ 1 = encodeEquation (a, b) := by simpa only [encodeEquation, ha, hb] using hecode
        have hpc : ρ 0 = encodeAProof (.closed (a, b)) := by simpa only [encodeAProof, he] using hpcode
        rw [hpc, he, checkArithmeticProof_encode]
        simp [inferAProof, htrace]
  · have hpcode := ((number_symmetryRowFormula ρ).1 hr).1
    exact symmetryRow_checked ρ hr (ih (ρ 2) (by omega) (ρ 3)
      ((number_leftProofChildFormula ρ).1 hc))
  · have hb : numberFormula ρ (binaryProofRowFormula 3) := hr.1
    have hlt := binaryProofRow_children_lt ρ 3 (by decide) hb
    exact transitivityRow_checked ρ hr
      (ih _ hlt.1 _ ((number_leftProofChildFormula ρ).1 hl))
      (ih _ hlt.2 _ ((number_rightProofChildFormula ρ).1 hh))
  · have hb : numberFormula ρ (binaryProofRowFormula 4) := hr.1
    have hlt := binaryProofRow_children_lt ρ 4 (by decide) hb
    exact congruenceRow_checked ρ false hr
      (ih _ hlt.1 _ ((number_leftProofChildFormula ρ).1 hl))
      (ih _ hlt.2 _ ((number_rightProofChildFormula ρ).1 hh))
  · have hb : numberFormula ρ (binaryProofRowFormula 5) := hr.1
    have hlt := binaryProofRow_children_lt ρ 5 (by decide) hb
    exact congruenceRow_checked ρ true hr
      (ih _ hlt.1 _ ((number_leftProofChildFormula ρ).1 hl))
      (ih _ hlt.2 _ ((number_rightProofChildFormula ρ).1 hh))
  · obtain ⟨hpair, houter, hproof, hin, hout⟩ := (number_instantiationRowFormula ρ).1 hr
    have hpl := Nat.right_le_pair (ρ 5) (ρ 2)
    have hpr := Nat.right_le_pair (ρ 4) (ρ 10)
    have hchild := ih (ρ 2) (by omega) (ρ 3) ((number_leftProofChildFormula ρ).1 hc)
    obtain ⟨a, ha⟩ := encodeATerm_surjective (ρ 5)
    obtain ⟨l, hl⟩ := encodeATerm_surjective (ρ 6)
    obtain ⟨r, hh⟩ := encodeATerm_surjective (ρ 7)
    have he : ρ 3 = encodeEquation (l, r) := by simpa only [encodeEquation, hl, hh] using hin
    have hsub := (number_proofSubstitutionCall ρ).1 hs
    rw [← ha, he, equationSubstitutionValue_encode] at hsub
    have houts : encodeATerm (substituteA (ρ 4) a l) = ρ 8 ∧
        encodeATerm (substituteA (ρ 4) a r) = ρ 9 :=
      Nat.pair_eq_pair.mp (hsub.symm.trans hout)
    exact instantiationRow_checked ρ a l r hr ha hl hh houts.1 houts.2 hchild
  · exact addCommRow_checked ρ h

/-- A row is skipped or carries a positive, fully checked local derivation.
Only registers 15 (table) and 16 (row index) are free. -/
def uniformProofRowFormula : NFormula :=
  .disj (betaFormula (.ref 15) (.ref 16) (.lit 0))
    (existsBelow 15 (.conj (.equal (.ref 0) (.ref 16))
      (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1))) proofRuleFormula)))

/-- One fixed formula for every proof/conclusion code, with a bounded universal
expanded using negation and existence. Its only free inputs are registers 0/1. -/
def uniformProofTraceFormula : NFormula :=
  .existsReg 15 (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1)))
    (.neg (.existsReg 16 (.conj (.neg (lessFormula (.ref 0) (.ref 16)))
      (.neg uniformProofRowFormula)))))

/-- The expanded bounded table condition, retaining the original environment
only to state the literal binder interpretation. It is not a formula atom. -/
def UniformProofTable (ρ : ℕ → ℕ) (table bound : ℕ) : Prop :=
  ∀ code, code ≤ bound → numberFormula
    (Function.update (Function.update ρ 15 table) 16 code) uniformProofRowFormula

theorem number_uniformProofTraceFormula_table (ρ : ℕ → ℕ) :
    numberFormula ρ uniformProofTraceFormula ↔
      ∃ table, ρ 1 + 1 = Nat.beta table (ρ 0) ∧ UniformProofTable ρ table (ρ 0) := by
  simp only [uniformProofTraceFormula, numberFormula, number_betaFormula,
    number_lessFormula, evalNumber, Function.update_apply]
  simp only [show (0 : ℕ) ≠ 15 by decide, show (1 : ℕ) ≠ 15 by decide,
    show (0 : ℕ) ≠ 16 by decide, if_false, if_true, not_exists, not_and, not_not]
  simp only [UniformProofTable, Nat.not_lt]

/-- A positive entry in any table satisfying the expanded rows is accepted by
THE EXISTING checker. Soundness is proved by strict induction on the proof code;
skipped zero rows can never be used as a child or root. -/
theorem uniformProofTable_checked (ρ : ℕ → ℕ) (table bound : ℕ)
    (ht : UniformProofTable ρ table bound) (code : ℕ) (hc : code ≤ bound)
    (e : ℕ) (he : Nat.beta table code = e + 1) :
    checkArithmeticProof code e = true := by
  induction code using Nat.strong_induction_on generalizing e with
  | h code ih =>
    have hrow := ht code hc
    simp only [uniformProofRowFormula, numberFormula, number_betaFormula,
      evalNumber, Function.update_apply] at hrow
    simp only [show (15 : ℕ) ≠ 16 by decide, if_false, if_true] at hrow
    rcases hrow with hzero | hrow
    · omega
    · obtain ⟨σ, hσ, hbody⟩ := (number_existsBelow _ 15 _).1 hrow
      have hs15 : σ 15 = table := by
        simpa only [Function.update_apply, show (15 : ℕ) ≠ 16 by decide,
          if_false, if_true] using hσ 15 le_rfl
      have hs16 : σ 16 = code := by
        simpa only [Function.update_self] using hσ 16 (by decide)
      simp only [numberFormula, number_betaFormula, evalNumber] at hbody
      have hs0 : σ 0 = code := hbody.1.trans hs16
      have hvalue : σ 1 + 1 = Nat.beta table code := by
        simpa only [hs15, hs0] using hbody.2.1
      have hs1 : σ 1 = e := by omega
      rw [← hs0, ← hs1]
      apply proofRuleFormula_checked σ hbody.2.2
      intro c hlt f hf
      have hlt' : c < code := by simpa only [hs0] using hlt
      apply ih c hlt' (by omega) f
      simpa only [hs15] using hf

/-- Uniform arithmetic proof-graph soundness on arbitrary raw codes. -/
theorem uniformProofTraceFormula_sound (ρ : ℕ → ℕ)
    (h : numberFormula ρ uniformProofTraceFormula) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨table, he, ht⟩ := (number_uniformProofTraceFormula_table ρ).1 h
  exact uniformProofTable_checked ρ table (ρ 0) ht (ρ 0) le_rfl (ρ 1) he.symm

/-- Total result code of the actual decoder and inference checker. This
computable function supplies completeness witnesses; it is never a formula atom. -/
def proofCheckingCode (code : ℕ) : ℕ :=
  match (decodeAProof code).bind inferAProof with
  | none => 0
  | some e => encodeEquation e + 1

theorem proofCheckingCode_encode (p : AProof) :
    proofCheckingCode (encodeAProof p) =
      match inferAProof p with | none => 0 | some e => encodeEquation e + 1 := by
  simp only [proofCheckingCode, decode_encodeAProof, Option.bind_some]

/-- Positive total-result codes are exactly the old Boolean checker's accepted
conclusions. Failure has the separate code zero, not an arbitrary conclusion. -/
theorem proofCheckingCode_eq_succ_iff (code result : ℕ) :
    proofCheckingCode code = result + 1 ↔ checkArithmeticProof code result = true := by
  obtain ⟨p, rfl⟩ := encodeAProof_surjective code
  obtain ⟨e, rfl⟩ := encodeEquation_surjective result
  rw [proofCheckingCode_encode, checkArithmeticProof_encode]
  cases hi : inferAProof p with
  | none => simp
  | some f => simp only [Nat.add_right_cancel_iff, Option.some.injEq,
      encodeEquation_injective.eq_iff]

/-- Fill the finite rule registers while retaining the actual trace table and
all registers outside this block. -/
def proofRowEnvironment (ρ : ℕ → ℕ) (v : Fin 15 → ℕ) (i : ℕ) : ℕ :=
  if h : i < 15 then v ⟨i, h⟩ else ρ i

theorem proofRowEnvironment_agrees (ρ : ℕ → ℕ) (v : Fin 15 → ℕ) :
    ∀ i, 15 ≤ i → proofRowEnvironment ρ v i = ρ i := by
  intro i hi
  simp only [proofRowEnvironment, dif_neg (Nat.not_lt.mpr hi)]

set_option maxHeartbeats 600000 in
/-- The actual accepted syntax determines every finite local witness. Child
entries are supplied by their actual smaller successful checks, not stipulated
as truth or independent semantic data. -/
theorem proofRuleFormula_complete (ρ : ℕ → ℕ) (p : AProof) (e : Equation)
    (h : inferAProof p = some e)
    (hchild : ∀ q f, encodeAProof q < encodeAProof p → inferAProof q = some f →
      Nat.beta (ρ 15) (encodeAProof q) = encodeEquation f + 1) :
    ∃ σ, (∀ i, 15 ≤ i → σ i = ρ i) ∧ σ 0 = encodeAProof p ∧
      σ 1 = encodeEquation e ∧ numberFormula σ proofRuleFormula := by
  cases p with
  | refl a =>
    have he : (a, a) = e := Option.some.inj h
    subst e
    let σ := proofRowEnvironment ρ ![encodeAProof (.refl a), encodeEquation (a, a),
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, ?_⟩
    apply Or.inl
    apply (reflexivityFormula_iff_check σ).2
    constructor
    · change checkArithmeticProof (encodeAProof (.refl a)) (encodeEquation (a, a)) = true
      exact (checkArithmeticProof_encode _ _).2 rfl
    · change encodeAProof (.refl a) % 8 = 0
      simp [encodeAProof]
  | closed f =>
    by_cases hf : checkClosed f = true
    · have he : f = e := by simpa [inferAProof, hf] using h
      subst e
      obtain ⟨n, hl, hr⟩ := (checkClosed_iff_trace f).1 hf
      let σ := proofRowEnvironment ρ ![encodeAProof (.closed f), encodeEquation f,
        0, 0, 0, 0, encodeATerm f.1, encodeATerm f.2, n + 1, n + 1, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inl ?_)⟩
      refine ⟨(number_closedProofRowFormula σ).2 ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
      · apply (number_proofClosedCall σ 6 8 (by decide) (by decide)).2
        change n + 1 = closedEvaluationCode (encodeATerm f.1)
        rw [closedEvaluationCode_encode, closedValueTrace_sound hl]
        rfl
      · apply (number_proofClosedCall σ 7 9 (by decide) (by decide)).2
        change n + 1 = closedEvaluationCode (encodeATerm f.2)
        rw [closedEvaluationCode_encode, closedValueTrace_sound hr]
        rfl
      · apply (number_lessFormula σ (.lit 0) (.ref 8)).2
        change 0 < n + 1
        omega
    · simp [inferAProof, hf] at h
  | symm p =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : (f.2, f.1) = e := by simpa [inferAProof, hf] using h
      subst e
      let σ := proofRowEnvironment ρ ![encodeAProof (.symm p), encodeEquation (f.2, f.1),
        encodeAProof p, encodeEquation f, 0, 0, encodeATerm f.1, encodeATerm f.2,
        0, 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨(number_symmetryRowFormula σ).2 ⟨rfl, rfl, rfl⟩, ?_⟩
      apply (number_leftProofChildFormula σ).2
      change Nat.beta (ρ 15) (encodeAProof p) = encodeEquation f + 1
      exact hchild p f (by simp only [encodeAProof]; omega) hf
  | trans p q =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        by_cases hm : f.2 = g.1
        · have he : (f.1, g.2) = e := by simpa [inferAProof, hf, hg, hm] using h
          subst e
          let σ := proofRowEnvironment ρ ![encodeAProof (.trans p q), encodeEquation (f.1, g.2),
            encodeAProof p, encodeEquation f, encodeAProof q, encodeEquation g,
            encodeATerm f.1, encodeATerm f.2, encodeATerm g.2, 0,
            Nat.pair (encodeAProof p) (encodeAProof q), 0, 0, 0, 0]
          refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
            Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
          refine ⟨?_, ?_, ?_⟩
          · apply (number_transitivityRowFormula σ).2
            refine ⟨⟨rfl, rfl⟩, rfl, ?_, rfl⟩
            change encodeEquation g = Nat.pair (encodeATerm f.2) (encodeATerm g.2)
            rw [hm]
            rfl
          · apply (number_leftProofChildFormula σ).2
            change Nat.beta (ρ 15) (encodeAProof p) = encodeEquation f + 1
            apply hchild p f _ hf
            have := Nat.left_le_pair (encodeAProof p) (encodeAProof q)
            simp only [encodeAProof]
            omega
          · apply (number_rightProofChildFormula σ).2
            change Nat.beta (ρ 15) (encodeAProof q) = encodeEquation g + 1
            apply hchild q g _ hg
            have := Nat.right_le_pair (encodeAProof p) (encodeAProof q)
            simp only [encodeAProof]
            omega
        · simp [inferAProof, hf, hg, hm] at h
  | plus p q =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        have he : (ATerm.plus f.1 g.1, ATerm.plus f.2 g.2) = e := by
          simpa [inferAProof, hf, hg] using h
        subst e
        let σ := proofRowEnvironment ρ ![encodeAProof (.plus p q),
          encodeEquation (.plus f.1 g.1, .plus f.2 g.2), encodeAProof p, encodeEquation f,
          encodeAProof q, encodeEquation g, encodeATerm f.1, encodeATerm f.2,
          encodeATerm g.1, encodeATerm g.2, Nat.pair (encodeAProof p) (encodeAProof q),
          Nat.pair (encodeATerm f.1) (encodeATerm g.1),
          Nat.pair (encodeATerm f.2) (encodeATerm g.2),
          encodeATerm (.plus f.1 g.1), encodeATerm (.plus f.2 g.2)]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
        refine ⟨(number_congruenceRowFormula σ 2 4).2
          ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
        · apply (number_leftProofChildFormula σ).2
          change Nat.beta (ρ 15) (encodeAProof p) = encodeEquation f + 1
          apply hchild p f _ hf
          have := Nat.left_le_pair (encodeAProof p) (encodeAProof q)
          simp only [encodeAProof]
          omega
        · apply (number_rightProofChildFormula σ).2
          change Nat.beta (ρ 15) (encodeAProof q) = encodeEquation g + 1
          apply hchild q g _ hg
          have := Nat.right_le_pair (encodeAProof p) (encodeAProof q)
          simp only [encodeAProof]
          omega
  | times p q =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        have he : (ATerm.times f.1 g.1, ATerm.times f.2 g.2) = e := by
          simpa [inferAProof, hf, hg] using h
        subst e
        let σ := proofRowEnvironment ρ ![encodeAProof (.times p q),
          encodeEquation (.times f.1 g.1, .times f.2 g.2), encodeAProof p, encodeEquation f,
          encodeAProof q, encodeEquation g, encodeATerm f.1, encodeATerm f.2,
          encodeATerm g.1, encodeATerm g.2, Nat.pair (encodeAProof p) (encodeAProof q),
          Nat.pair (encodeATerm f.1) (encodeATerm g.1),
          Nat.pair (encodeATerm f.2) (encodeATerm g.2),
          encodeATerm (.times f.1 g.1), encodeATerm (.times f.2 g.2)]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
        refine ⟨(number_congruenceRowFormula σ 3 5).2
          ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
        · apply (number_leftProofChildFormula σ).2
          change Nat.beta (ρ 15) (encodeAProof p) = encodeEquation f + 1
          apply hchild p f _ hf
          have := Nat.left_le_pair (encodeAProof p) (encodeAProof q)
          simp only [encodeAProof]
          omega
        · apply (number_rightProofChildFormula σ).2
          change Nat.beta (ρ 15) (encodeAProof q) = encodeEquation g + 1
          apply hchild q g _ hg
          have := Nat.right_le_pair (encodeAProof p) (encodeAProof q)
          simp only [encodeAProof]
          omega
  | inst i a p =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : substituteEquation i a f = e := by simpa [inferAProof, hf] using h
      subst e
      let σ := proofRowEnvironment ρ ![encodeAProof (.inst i a p),
        encodeEquation (substituteEquation i a f), encodeAProof p, encodeEquation f, i,
        encodeATerm a, encodeATerm f.1, encodeATerm f.2,
        encodeATerm (substituteA i a f.1), encodeATerm (substituteA i a f.2),
        Nat.pair (encodeATerm a) (encodeAProof p),
        Nat.pair i (Nat.pair (encodeATerm a) (encodeAProof p)), 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩
      refine ⟨(number_instantiationRowFormula σ).2 ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · apply (number_leftProofChildFormula σ).2
        change Nat.beta (ρ 15) (encodeAProof p) = encodeEquation f + 1
        apply hchild p f _ hf
        have hl := Nat.right_le_pair (encodeATerm a) (encodeAProof p)
        have hr := Nat.right_le_pair i (Nat.pair (encodeATerm a) (encodeAProof p))
        simp only [encodeAProof]
        omega
      · apply (number_proofSubstitutionCall σ).2
        exact (equationSubstitutionValue_encode i a f).symm
  | addComm a b =>
    have he : (ATerm.plus a b, ATerm.plus b a) = e := Option.some.inj h
    subst e
    let σ := proofRowEnvironment ρ ![encodeAProof (.addComm a b),
      encodeEquation (.plus a b, .plus b a), 0, 0, 0, 0, encodeATerm a, encodeATerm b,
      0, 0, Nat.pair (encodeATerm a) (encodeATerm b),
      Nat.pair (encodeATerm b) (encodeATerm a), 0,
      encodeATerm (.plus a b), encodeATerm (.plus b a)]
    refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩
    exact (number_addCommRowFormula σ).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A concrete beta code exists for the complete successful-checker table through
any requested bound. Rejected rows are zero; no rejection predicate is assumed. -/
theorem uniformProofTable_exists (ρ : ℕ → ℕ) (bound : ℕ) :
    ∃ table, UniformProofTable ρ table bound ∧
      ∀ code, code ≤ bound → Nat.beta table code = proofCheckingCode code := by
  let values := List.ofFn (fun i : Fin (bound + 1) => proofCheckingCode i)
  let table := traceSequenceCode values
  have lookup (code : ℕ) (hc : code ≤ bound) :
      Nat.beta table code = proofCheckingCode code := by
    have hi : code < values.length := by simpa [values] using Nat.lt_succ_of_le hc
    calc
      Nat.beta table code = values[code] := traceSequenceCode_lookup values ⟨code, hi⟩
      _ = proofCheckingCode code := by simp only [values, List.getElem_ofFn]
  refine ⟨table, ?_, lookup⟩
  intro code hc
  obtain ⟨p, rfl⟩ := encodeAProof_surjective code
  let base := Function.update (Function.update ρ 15 table) 16 (encodeAProof p)
  change numberFormula base uniformProofRowFormula
  have hb15 : base 15 = table := by simp [base]
  have hb16 : base 16 = encodeAProof p := by simp [base]
  cases hi : inferAProof p with
  | none =>
    apply Or.inl
    rw [number_betaFormula]
    simp only [evalNumber, hb15, hb16, lookup _ hc, proofCheckingCode_encode, hi]
  | some e =>
    obtain ⟨σ, hσ, hs0, hs1, hs⟩ := proofRuleFormula_complete base p e hi (by
      intro q f hlt hq
      rw [hb15, lookup _ (by omega), proofCheckingCode_encode, hq])
    apply Or.inr
    apply (number_existsBelow base 15 _).2
    refine ⟨σ, hσ, ?_⟩
    have hs15 : σ 15 = table := (hσ 15 le_rfl).trans hb15
    have hs16 : σ 16 = encodeAProof p := (hσ 16 (by decide)).trans hb16
    simp only [numberFormula, number_betaFormula, evalNumber]
    refine ⟨hs0.trans hs16.symm, ?_, hs⟩
    rw [hs1, hs15, hs0, lookup _ hc, proofCheckingCode_encode, hi]

/-- Exact equivalence in both directions for all RAW proof and conclusion codes.
The left side is one fixed finite arithmetic formula, not a checker atom. -/
-- Review role: MAIN | Logicality.NativeArithmetic.number_uniformProofTraceFormula
theorem number_uniformProofTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ uniformProofTraceFormula ↔ checkArithmeticProof (ρ 0) (ρ 1) = true := by
  constructor
  · exact uniformProofTraceFormula_sound ρ
  · intro hc
    obtain ⟨table, ht, hlookup⟩ := uniformProofTable_exists ρ (ρ 0)
    apply (number_uniformProofTraceFormula_table ρ).2
    refine ⟨table, ?_, ht⟩
    exact ((hlookup (ρ 0) le_rfl).trans ((proofCheckingCode_eq_succ_iff _ _).2 hc)).symm

/-- Native exactness is derived for the full prepared state, retaining arbitrary
original content. No external interpretation or semantic-model field is supplied. -/
-- Review role: MAIN | Logicality.NativeArithmetic.native_uniformProofTraceFormula
theorem native_uniformProofTraceFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) uniformProofTraceFormula ↔
      checkArithmeticProof (ρ 0) (ρ 1) = true :=
  (nativeFormula_prepare s ρ _).trans (number_uniformProofTraceFormula ρ)

/-- The uniform arithmetic check graph has the original full reproductive event
and both native formula witnesses; it does not redefine the successor as a machine. -/
theorem uniformProofTraceFormula_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : checkArithmeticProof (ρ 0) (ρ 1) = true) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) uniformProofTraceFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) uniformProofTraceFormula :=
  preparedFormula_reproduction s hs ρ _ ((number_uniformProofTraceFormula ρ).2 h)

/-- A native arithmetic proof trace yields the already-proved full reproductive
proof/equation witness with actual native truth, rather than an assumed truth bit. -/
theorem uniformProofTrace_checkedWitness {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : NativeFormula (prepareRegisters s ρ) uniformProofTraceFormula) :
    ∃ p e, decodeAProof (ρ 0) = some p ∧ decodeEquation (ρ 1) = some e ∧
      (arithmeticDatum compact).Event (arithmeticPacket s e p)
        (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 :=
  checkedCode_reproductiveWitness s hs (ρ 0) (ρ 1)
    ((native_uniformProofTraceFormula s ρ).1 h)

end Drk.Logicality.NativeArithmetic
