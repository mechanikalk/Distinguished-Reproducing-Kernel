import Drk.Papers.Logicality.BoundedProofChecking
import Drk.Papers.Logicality.TraceScope

/-! The restricted arithmetic trace fragment, recognized from its actual syntax.
Numeral replacement retains explicit binders. Completeness below concerns this
fragment and the finite trace checker; it is not a truth oracle in that checker. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Supported trace shapes. The side conditions forbid capture inside the
explicit order and bounded-universal abbreviations. -/
inductive TraceSupported : NFormula → Prop where
  | equal (a b : ATerm) : TraceSupported (.equal a b)
  | notEqual (a b : ATerm) : TraceSupported (.neg (.equal a b))
  | notLess (k : ℕ) (a b : ATerm)
      (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
      TraceSupported (.neg (lessAt k a b))
  | conj {a b : NFormula} : TraceSupported a → TraceSupported b → TraceSupported (.conj a b)
  | disj {a b : NFormula} : TraceSupported a → TraceSupported b → TraceSupported (.disj a b)
  | existsReg (i : ℕ) {body : NFormula} : TraceSupported body → TraceSupported (.existsReg i body)
  | bounded (i k : ℕ) (bound : ATerm) {row : NFormula}
      (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
      TraceSupported row → TraceSupported (boundedAt i k bound row)

/-- Executable recognition of the restricted trace fragment, including exact
retained order binders and the exact bounded universal expansion. -/
def traceSupported : NFormula → Bool
  | .equal _ _ => true
  | .conj a b => traceSupported a && traceSupported b
  | .disj a b => traceSupported a && traceSupported b
  | .existsReg _ body => traceSupported body
  | .neg (.equal _ _) => true
  | .neg (.existsReg i (.conj
      (.neg (.existsReg k (.equal (.plus (.plus bound (.ref r)) (.lit 1)) (.ref s))))
      (.neg row))) =>
      decide (r = k ∧ s = i ∧ k ≠ i ∧ i ∉ termRegisters bound ∧ k ∉ termRegisters bound) &&
        traceSupported row
  | .neg (.existsReg k (.equal (.plus (.plus a (.ref r)) (.lit 1)) b)) =>
      decide (r = k ∧ k ∉ termRegisters a ∧ k ∉ termRegisters b)
  | _ => false

/-- Formula-node count ignores numerical literal sizes, so numeral replacement
preserves it exactly. -/
def traceFormulaNodes : NFormula → ℕ
  | .equal _ _ => 1
  | .conj a b | .disj a b => traceFormulaNodes a + traceFormulaNodes b + 1
  | .neg a | .existsReg _ a => traceFormulaNodes a + 1

theorem traceFormulaNodes_substitute (i n : ℕ) (φ : NFormula) :
    traceFormulaNodes (substituteNFormula i n φ) = traceFormulaNodes φ := by
  induction φ with
  | equal a b => rfl
  | conj a b ha hb | disj a b ha hb => simp [substituteNFormula, traceFormulaNodes, ha, hb]
  | neg a ha => simp [substituteNFormula, traceFormulaNodes, ha]
  | existsReg j body ih =>
    by_cases h : j = i <;> simp [substituteNFormula, traceFormulaNodes, h, ih]

theorem traceSupported_recognizes {φ : NFormula} (h : TraceSupported φ) :
    traceSupported φ = true := by
  induction h with
  | equal a b => rfl
  | notEqual a b => rfl
  | notLess k a b ha hb => simp [lessAt, traceSupported, ha, hb]
  | conj ha hb iha ihb => simp [traceSupported, iha, ihb]
  | disj ha hb iha ihb => simp [traceSupported, iha, ihb]
  | existsReg i h ih => simpa [traceSupported] using ih
  | bounded i k bound hik hi hk h ih =>
    simp [boundedAt, lessAt, traceSupported, hik, hi, hk, ih]

theorem traceSupported_sound (φ : NFormula) :
    traceSupported φ = true → TraceSupported φ := by
  fun_induction traceSupported φ with
  | case1 a b => intro _; exact .equal a b
  | case2 a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .conj (iha h.1) (ihb h.2)
  | case3 a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .disj (iha h.1) (ihb h.2)
  | case4 i body ih => intro h; exact .existsReg i (ih h)
  | case5 a b => intro _; exact .notEqual a b
  | case6 i k bound r s row ih =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr, hs, hik, hi, hk⟩, hrow⟩ := h
    subst r
    subst s
    exact .bounded i k bound hik hi hk (ih hrow)
  | case7 k a r b =>
    intro h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hr, ha, hb⟩ := h
    subst r
    exact .notLess k a b ha hb
  | case8 => simp

theorem traceSupported_iff (φ : NFormula) :
    traceSupported φ = true ↔ TraceSupported φ :=
  ⟨traceSupported_sound φ, traceSupported_recognizes⟩

theorem traceSupported_substitute {φ : NFormula} (h : TraceSupported φ) (j n : ℕ) :
    TraceSupported (substituteNFormula j n φ) := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb =>
    by_cases hkj : k = j
    · simpa [substituteNFormula, lessAt, hkj] using (TraceSupported.notLess k a b ha hb)
    · have ha' : k ∉ termRegisters (substituteA j (.lit n) a) := by
        rw [termRegisters_substituteNumeral]
        exact fun hm => ha (Finset.mem_erase.mp hm).2
      have hb' : k ∉ termRegisters (substituteA j (.lit n) b) := by
        rw [termRegisters_substituteNumeral]
        exact fun hm => hb (Finset.mem_erase.mp hm).2
      simpa [substituteNFormula, lessAt, substituteA, hkj] using
        (TraceSupported.notLess k (substituteA j (.lit n) a) (substituteA j (.lit n) b) ha' hb')
  | conj ha hb iha ihb => exact .conj iha ihb
  | disj ha hb iha ihb => exact .disj iha ihb
  | existsReg i h ih =>
    by_cases hij : i = j
    · simpa [substituteNFormula, hij] using (TraceSupported.existsReg i h)
    · simpa [substituteNFormula, hij] using (TraceSupported.existsReg i ih)
  | @bounded i k bound row hik hi hk h ih =>
    by_cases hij : i = j
    · simpa [substituteNFormula, boundedAt, hij] using
        (TraceSupported.bounded i k bound hik hi hk h)
    · have hi' : i ∉ termRegisters (substituteA j (.lit n) bound) := by
        rw [termRegisters_substituteNumeral]
        exact fun hm => hi (Finset.mem_erase.mp hm).2
      have hk' : k ∉ termRegisters (substituteA j (.lit n) bound) := by
        rw [termRegisters_substituteNumeral]
        exact fun hm => hk (Finset.mem_erase.mp hm).2
      have hh := TraceSupported.bounded i k (substituteA j (.lit n) bound) hik hi' hk' ih
      by_cases hkj : k = j
      · have hsub : substituteA j (.lit n) bound = bound := by
          apply substituteA_numeral_of_not_mem
          simpa [← hkj] using hk
        simpa [substituteNFormula, boundedAt, lessAt, substituteA, hij, hkj, hsub] using hh
      · simpa [substituteNFormula, boundedAt, lessAt, substituteA, hij, hkj] using hh

theorem traceSupported_substitute_bool (φ : NFormula) (h : traceSupported φ = true)
    (i n : ℕ) : traceSupported (substituteNFormula i n φ) = true :=
  traceSupported_recognizes (traceSupported_substitute (traceSupported_sound φ h) i n)

/-- Every true closed formula in the supported fragment has an accepted finite
certificate. Semantic truth is a premise of this metatheorem, never an executable
checker branch. Existential and finite witness selection here proves existence;
this theorem does not assert an extracted total proof-search program. -/
theorem traceSupported_derivation (φ : NFormula) (hs : TraceSupported φ)
    (hclosed : formulaRegisters φ = ∅) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, inferTraceProof p = some φ := by
  classical
  suffices h : ∀ N φ, traceFormulaNodes φ = N → TraceSupported φ →
      formulaRegisters φ = ∅ → numberFormula ρ φ →
      ∃ p : TraceProof, inferTraceProof p = some φ from
    h (traceFormulaNodes φ) φ rfl hs hclosed htrue
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro φ hn hs hc ht
    cases hs with
    | equal a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = ∅ ∧ termRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      have va := closedValue_of_termRegisters_eq_empty ρ a ha
      have vb := closedValue_of_termRegisters_eq_empty ρ b hb
      change evalNumber ρ a = evalNumber ρ b at ht
      refine ⟨.base (.eq (.closed (a, b))), ?_⟩
      simp [inferTraceProof, inferNProof, inferAProof, checkClosed, va, vb, ht]
    | notEqual a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = ∅ ∧ termRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      have va := closedValue_of_termRegisters_eq_empty ρ a ha
      have vb := closedValue_of_termRegisters_eq_empty ρ b hb
      change evalNumber ρ a ≠ evalNumber ρ b at ht
      refine ⟨.base (.neqClosed a b), ?_⟩
      simp [inferTraceProof, inferNProof, checkClosedNe, va, vb, ht]
    | notLess k a b ha hb =>
      have hc' : termRegisters a ∪ termRegisters b = ∅ := by
        simpa [formulaRegisters, lessAt, termRegisters, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb] using hc
      obtain ⟨ca, cb⟩ := Finset.union_eq_empty.mp hc'
      have va := closedValue_of_termRegisters_eq_empty ρ a ca
      have vb := closedValue_of_termRegisters_eq_empty ρ b cb
      have hle : evalNumber ρ b ≤ evalNumber ρ a := by
        have hnlt : ¬ evalNumber ρ a < evalNumber ρ b :=
          fun hlt => ht ((number_lessAt_closed ρ k a b _ _ va vb).2 hlt)
        omega
      exact ⟨.closedNotLess k a b, inferTraceProof_closedNotLess k a b _ _ va vb hle⟩
    | @conj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = ∅ ∧ formulaRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      obtain ⟨pa, hpa⟩ := ih (traceFormulaNodes a) (by simp [traceFormulaNodes] at hn; omega)
        a rfl ha ca ht.1
      obtain ⟨pb, hpb⟩ := ih (traceFormulaNodes b) (by simp [traceFormulaNodes] at hn; omega)
        b rfl hb cb ht.2
      exact ⟨.conj pa pb, by simp [inferTraceProof, hpa, hpb]⟩
    | @disj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = ∅ ∧ formulaRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      cases ht with
      | inl ht =>
        obtain ⟨pa, hpa⟩ := ih (traceFormulaNodes a) (by simp [traceFormulaNodes] at hn; omega)
          a rfl ha ca ht
        exact ⟨.disjLeft pa b, by simp [inferTraceProof, hpa]⟩
      | inr ht =>
        obtain ⟨pb, hpb⟩ := ih (traceFormulaNodes b) (by simp [traceFormulaNodes] at hn; omega)
          b rfl hb cb ht
        exact ⟨.disjRight a pb, by simp [inferTraceProof, hpb]⟩
    | @existsReg i body hs =>
      obtain ⟨n, ht⟩ := ht
      have cs : formulaRegisters (substituteNFormula i n body) = ∅ := by
        rw [formulaRegisters_substituteNFormula]
        exact hc
      have ts : numberFormula ρ (substituteNFormula i n body) :=
        (number_substituteNFormula ρ i n body).2 ht
      obtain ⟨p, hp⟩ := ih (traceFormulaNodes (substituteNFormula i n body))
        (by rw [traceFormulaNodes_substitute]; simp [traceFormulaNodes] at hn; omega)
        _ rfl (traceSupported_substitute hs i n) cs ts
      exact ⟨.existsIntro i n body p, by simp [inferTraceProof, hp]⟩
    | @bounded i k bound row hik hi hk hs =>
      have hc' : termRegisters bound ∪ (formulaRegisters row).erase i = ∅ := by
        simpa [boundedAt, lessAt, formulaRegisters, termRegisters,
          Finset.erase_union_distrib, Finset.erase_eq_of_notMem hi,
          Finset.erase_eq_of_notMem hk, Finset.erase_insert_of_ne hik,
          Finset.erase_insert_of_ne hik.symm, Finset.erase_insert hi, hik, Ne.symm hik] using hc
      obtain ⟨cb, cr⟩ := Finset.union_eq_empty.mp hc'
      let B := evalNumber ρ bound
      have hb : closedValue bound = some B := closedValue_of_termRegisters_eq_empty ρ bound cb
      have hall := (number_boundedAt ρ i k bound row B hb hik).1 ht
      have hchildren : ∀ j : Fin (B + 1), ∃ p : TraceProof,
          inferTraceProof p = some (substituteNFormula i j row) := by
        intro j
        have cs : formulaRegisters (substituteNFormula i j row) = ∅ := by
          rw [formulaRegisters_substituteNFormula]
          exact cr
        have ts : numberFormula ρ (substituteNFormula i j row) :=
          (number_substituteNFormula ρ i j row).2 (hall j (by omega))
        apply ih (traceFormulaNodes (substituteNFormula i j row))
          (by rw [traceFormulaNodes_substitute]; simp [boundedAt, lessAt, traceFormulaNodes] at hn; omega)
          _ rfl (traceSupported_substitute hs i j) cs ts
      choose proofs hproofs using hchildren
      let children := List.ofFn proofs
      refine ⟨.bounded i k bound row children,
        inferTraceProof_bounded i k bound row children B hb hik (by simp [children]) ?_⟩
      intro j
      change inferTraceProof ((List.ofFn proofs).get j) = _
      rw [List.get_ofFn]
      exact hproofs _

theorem traceSupported_complete (φ : NFormula) (hclosed : formulaRegisters φ = ∅)
    (hsupported : traceSupported φ = true) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, inferTraceProof p = some φ :=
  traceSupported_derivation φ (traceSupported_sound φ hsupported) hclosed ρ htrue

end Drk.Logicality.NativeArithmetic
