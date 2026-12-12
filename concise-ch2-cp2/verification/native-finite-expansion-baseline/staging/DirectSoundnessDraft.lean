import Concise.ConstructiveWitness

/-! Private direct soundness for the unchanged native proof syntax. The proofs
follow the structural inferencers, without comparison to the inherited checker.
Number semantics, substitution and Nat arithmetic remain the existing substrate.
No geometric interpretation or universal internal completeness is asserted. -/
namespace Concise.DirectSoundnessDraft
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTreeChecker

theorem accepted_iff_infer (p : TraceProof) (φ : NFormula) :
    ConstructiveTraceChecker.check p φ = true ↔
      ConstructiveTraceChecker.infer p = some φ :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

theorem arithmetic_sound (p : AProof) (e : Equation)
    (h : inferAProofConstructive p = some e) (ρ : ℕ → ℕ) :
    evalNumber ρ e.1 = evalNumber ρ e.2 := by
  induction p generalizing e ρ with
  | refl a => cases Option.some.inj h; rfl
  | closed f =>
    by_cases hc : checkClosedConstructive f = true
    · have he : f = e := by simpa [inferAProofConstructive, hc] using h
      subst e
      cases hl : closedValue f.1 <;> cases hr : closedValue f.2 <;>
        simp [checkClosedConstructive, OptionLeafCore.checkEq, OptionLeafCore.checkPair, hl, hr] at hc
      exact (evalNumber_closedValue ρ _ _ hl).trans
        (hc.trans (evalNumber_closedValue ρ _ _ hr).symm)
    · simp [inferAProofConstructive, hc] at h
  | symm p ih =>
    cases hp : inferAProofConstructive p with
    | none => simp [inferAProofConstructive, hp] at h
    | some f =>
      have he : (f.2, f.1) = e := by simpa [inferAProofConstructive, hp] using h
      subst e
      exact (ih f hp ρ).symm
  | trans p q ihp ihq =>
    cases hp : inferAProofConstructive p <;> cases hq : inferAProofConstructive q <;>
      simp [inferAProofConstructive, hp, hq] at h
    obtain ⟨hm, rfl⟩ := h
    exact (ihp _ hp ρ).trans (by simpa only [hm] using ihq _ hq ρ)
  | plus p q ihp ihq | times p q ihp ihq =>
    cases hp : inferAProofConstructive p <;> cases hq : inferAProofConstructive q <;>
      simp [inferAProofConstructive, hp, hq] at h
    cases h
    simp only [evalNumber, ihp _ hp ρ, ihq _ hq ρ]
  | inst i a p ih =>
    cases hp : inferAProofConstructive p with
    | none => simp [inferAProofConstructive, hp] at h
    | some f =>
      have he : substituteEquation i a f = e := by simpa [inferAProofConstructive, hp] using h
      subst e
      simp only [substituteEquation, evalNumber_substituteA]
      exact ih f hp _
  | addComm a b => cases Option.some.inj h; exact Nat.add_comm _ _

/-- Pointwise valuations suffice; no function equality or classical update
identity is needed to interpret terms or formulas. -/
theorem eval_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (a : ATerm) :
    evalNumber ρ a = evalNumber σ a := by
  induction a with
  | lit n => rfl
  | ref i => exact h i
  | plus a b ha hb => exact congrArg₂ Nat.add ha hb
  | times a b ha hb => exact congrArg₂ Nat.mul ha hb

theorem formula_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (φ : NFormula) :
    numberFormula ρ φ ↔ numberFormula σ φ := by
  induction φ generalizing ρ σ with
  | equal a b =>
    change evalNumber ρ a = evalNumber ρ b ↔ evalNumber σ a = evalNumber σ b
    exact ⟨fun he => (eval_congr ρ σ h a).symm.trans (he.trans (eval_congr ρ σ h b)),
      fun he => (eval_congr ρ σ h a).trans (he.trans (eval_congr ρ σ h b).symm)⟩
  | conj a b ha hb => exact and_congr (ha ρ σ h) (hb ρ σ h)
  | disj a b ha hb => exact or_congr (ha ρ σ h) (hb ρ σ h)
  | neg a ha => exact not_congr (ha ρ σ h)
  | existsReg i body ih =>
    apply exists_congr
    intro n
    apply ih
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
    · simpa only [Function.update_of_ne hj] using h j

/-- Exact capture-avoiding substitution over all original formulas, proved
using pointwise updates rather than the classical library update identities. -/
theorem formula_substitution (ρ : Nat → Nat) (i n : Nat) (φ : NFormula) :
    numberFormula ρ (substituteNFormula i n φ) ↔
      numberFormula (Function.update ρ i n) φ := by
  induction φ generalizing ρ with
  | equal a b => simp only [substituteNFormula, numberFormula, evalNumber_substituteA, evalNumber]
  | conj a b ha hb => exact and_congr (ha ρ) (hb ρ)
  | disj a b ha hb => exact or_congr (ha ρ) (hb ρ)
  | neg a ha => exact not_congr (ha ρ)
  | existsReg j body ih =>
    by_cases hji : j = i
    · subst j
      simp only [substituteNFormula, numberFormula]
      apply exists_congr
      intro m
      apply formula_congr
      intro k
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hk]
    · simp only [substituteNFormula, if_neg hji, numberFormula]
      apply exists_congr
      intro m
      refine (ih _).trans (formula_congr _ _ ?_ body)
      intro k
      by_cases hki : k = i
      · subst k
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hji)]
      · by_cases hkj : k = j
        · subst k
          simp only [Function.update_self, Function.update_of_ne hji]
        · simp only [Function.update_of_ne hki, Function.update_of_ne hkj]

theorem formula_sound (p : NProof) (φ : NFormula)
    (h : inferNProofConstructive p = some φ) (ρ : ℕ → ℕ) : numberFormula ρ φ := by
  induction p generalizing φ ρ with
  | eq p =>
    cases hp : inferAProofConstructive p with
    | none => simp [inferNProofConstructive, hp] at h
    | some e =>
      have he : NFormula.equal e.1 e.2 = φ := by simpa [inferNProofConstructive, hp] using h
      subst φ
      exact arithmetic_sound p e hp ρ
  | neqClosed a b =>
    by_cases hc : checkClosedNeConstructive a b = true
    · have he : NFormula.neg (.equal a b) = φ := by simpa [inferNProofConstructive, hc] using h
      subst φ
      cases ha : closedValue a <;> cases hb : closedValue b <;>
        simp [checkClosedNeConstructive, OptionLeafCore.checkNe, OptionLeafCore.checkPair, ha, hb] at hc
      simpa only [numberFormula, evalNumber_closedValue ρ _ _ ha,
        evalNumber_closedValue ρ _ _ hb] using hc
    · simp [inferNProofConstructive, hc] at h
  | conj p q ihp ihq =>
    cases hp : inferNProofConstructive p <;> cases hq : inferNProofConstructive q <;>
      simp [inferNProofConstructive, hp, hq] at h
    subst φ
    exact ⟨ihp _ hp ρ, ihq _ hq ρ⟩
  | disjLeft p ψ ih =>
    cases hp : inferNProofConstructive p <;> simp [inferNProofConstructive, hp] at h
    subst φ
    exact Or.inl (ih _ hp ρ)
  | disjRight ψ q ih =>
    cases hq : inferNProofConstructive q <;> simp [inferNProofConstructive, hq] at h
    subst φ
    exact Or.inr (ih _ hq ρ)
  | existsIntro i n body p ih =>
    cases hp : inferNProofConstructive p with
    | none => simp [inferNProofConstructive, hp] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by simpa [inferNProofConstructive, hp, hs] using h
        subst φ
        exact ⟨n, (formula_substitution ρ i n body).1 (by simpa only [← hs] using ih ψ hp ρ)⟩
      · simp [inferNProofConstructive, hp, hs] at h
  | allIntro i p ih =>
    cases hp : inferNProofConstructive p <;> simp [inferNProofConstructive, hp] at h
    subst φ
    rintro ⟨n, hn⟩
    exact hn (ih _ hp (Function.update ρ i n))

/-- All trace constructors, including arbitrary bounded child lists. -/
theorem trace_sound (p : TraceProof) : ∀ φ,
    ConstructiveTraceChecker.infer p = some φ → ∀ ρ, numberFormula ρ φ := by
  refine TraceProof.rec
    (motive_1 := fun p => ∀ φ, ConstructiveTraceChecker.infer p = some φ →
      ∀ ρ, numberFormula ρ φ)
    (motive_2 := fun ps => ∀ i row start,
      ConstructiveTraceChecker.checkChildren i row start ps = true →
      ∀ ρ j, j < ps.length → numberFormula ρ (substituteNFormula i (start + j) row))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q φ h ρ
    exact formula_sound q φ h ρ
  · intro k a b φ h ρ
    change (do
      let m ← closedValue a
      let n ← closedValue b
      if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = some φ at h
    cases ha : closedValue a with
    | none => simp [ha] at h
    | some m =>
      cases hb : closedValue b with
      | none => simp [ha, hb] at h
      | some n =>
        by_cases hle : n ≤ m
        · have he : NFormula.neg (lessAt k a b) = φ := by simpa [ha, hb, hle] using h
          subst φ
          exact fun hn => (Nat.not_lt_of_ge hle) ((number_lessAt_closed ρ k a b m n ha hb).1 hn)
        · simp [ha, hb, hle] at h
  · intro q r ihq ihr φ h ρ
    cases hq : ConstructiveTraceChecker.infer q <;>
      cases hr : ConstructiveTraceChecker.infer r <;>
      simp [ConstructiveTraceChecker.infer_conj, hq, hr] at h
    subst φ
    exact ⟨ihq _ hq ρ, ihr _ hr ρ⟩
  · intro q ψ ih φ h ρ
    cases hq : ConstructiveTraceChecker.infer q <;>
      simp [ConstructiveTraceChecker.infer_left, hq] at h
    subst φ
    exact Or.inl (ih _ hq ρ)
  · intro ψ q ih φ h ρ
    cases hq : ConstructiveTraceChecker.infer q <;>
      simp [ConstructiveTraceChecker.infer_right, hq] at h
    subst φ
    exact Or.inr (ih _ hq ρ)
  · intro i n body q ih φ h ρ
    cases hq : ConstructiveTraceChecker.infer q with
    | none => simp [ConstructiveTraceChecker.infer_exists, hq] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by
          simpa [ConstructiveTraceChecker.infer_exists, hq, hs] using h
        subst φ
        exact ⟨n, (formula_substitution ρ i n body).1
          (by simpa only [← hs] using ih ψ hq ρ)⟩
      · simp [ConstructiveTraceChecker.infer_exists, hq, hs] at h
  · intro i k bound row ps ih φ h ρ
    cases hb : closedValue bound with
    | none => simp [ConstructiveTraceChecker.infer_bounded, hb] at h
    | some B =>
      by_cases hc : k ≠ i ∧ ps.length = B + 1 ∧
          ConstructiveTraceChecker.checkChildren i row 0 ps = true
      · have he : boundedAt i k bound row = φ := by
          simpa [ConstructiveTraceChecker.infer_bounded, hb, hc] using h
        subst φ
        -- Only constructive introduction of the negative bounded formula is needed.
        rintro ⟨j, hj, hrow⟩
        have hjB : j ≤ B := by
          apply Nat.le_of_not_gt
          intro hBj
          apply hj
          change ∃ v, evalNumber (Function.update (Function.update ρ i j) k v)
            (.plus (.plus bound (.ref k)) (.lit 1)) =
            evalNumber (Function.update (Function.update ρ i j) k v) (.ref i)
          refine ⟨j - B - 1, ?_⟩
          simp only [evalNumber, evalNumber_closedValue _ bound B hb,
            Function.update_self, Function.update_of_ne hc.1.symm]
          omega
        have hjlen : j < ps.length := by omega
        exact hrow ((formula_substitution ρ i j row).1
          (by simpa using ih i row 0 hc.2.2 ρ j hjlen))
      · simp [ConstructiveTraceChecker.infer_bounded, hb, hc] at h
  · intro i row start h ρ j hj
    exact False.elim (Nat.not_lt_zero j hj)
  · intro q qs ihq ihqs i row start h ρ j hj
    have hh : ConstructiveTraceChecker.infer q = some (substituteNFormula i start row) ∧
        ConstructiveTraceChecker.checkChildren i row (start + 1) qs = true := by
      simpa only [ConstructiveTraceChecker.children_cons, Bool.and_eq_true, decide_eq_true_eq] using h
    cases j with
    | zero => simpa using ihq _ hh.1 ρ
    | succ j =>
      have hj' : j < qs.length := Nat.lt_of_succ_lt_succ hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using ihqs i row (start + 1) hh.2 ρ j hj'

/-- Soundness from the structural tree check; no legacy-checker comparison. -/
theorem check_sound (p : TraceProof) (φ : NFormula)
    (h : ConstructiveTraceChecker.check p φ = true) (ρ : Nat → Nat) : numberFormula ρ φ :=
  trace_sound p φ ((accepted_iff_infer p φ).1 h) ρ

/-- All raw code pairs: decoded formulas are interpreted directly. No encoder
round trip or equality with the old raw checker is required. -/
theorem raw_sound (proofCode formulaCode : Nat) (φ : NFormula)
    (hdecode : ConstructiveCodecs.decodeNFormula formulaCode = some φ)
    (hcheck : ConstructiveCodecs.checkTraceProofCode proofCode formulaCode = true)
    (ρ : Nat → Nat) : numberFormula ρ φ := by
  cases hp : ConstructiveCodecs.decodeTraceProof proofCode with
  | none => simp [ConstructiveCodecs.checkTraceProofCode, hp] at hcheck
  | some p =>
    have htree : ConstructiveTraceChecker.check p φ = true := by
      simpa only [ConstructiveCodecs.checkTraceProofCode, hp, hdecode] using hcheck
    exact check_sound p φ htree ρ

/-- Unconditional acceptance-to-truth for every pair of raw natural codes.
The existential conclusion retains the exact actual decoded formula. -/
theorem raw_acceptance_sound (proofCode formulaCode : Nat)
    (hcheck : ConstructiveCodecs.checkTraceProofCode proofCode formulaCode = true) :
    ∃ φ, ConstructiveCodecs.decodeNFormula formulaCode = some φ ∧
      ∀ ρ, numberFormula ρ φ := by
  cases hp : ConstructiveCodecs.decodeTraceProof proofCode with
  | none => simp [ConstructiveCodecs.checkTraceProofCode, hp] at hcheck
  | some p =>
    cases hf : ConstructiveCodecs.decodeNFormula formulaCode with
    | none => simp [ConstructiveCodecs.checkTraceProofCode, hp, hf] at hcheck
    | some φ => exact ⟨φ, rfl, raw_sound proofCode formulaCode φ hf hcheck⟩

end Concise.DirectSoundnessDraft
