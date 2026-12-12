import Concise.ConstructiveScope
import Concise.ConstructiveTraceChecker
import Concise.ConstructiveSoundness

/-! Exploratory direct completeness with constructive scope data. No legacy
Finset scope/completeness bridge is used. Semantic truth remains an input;
arbitrary bounded rows retain their separately audited classical boundary. -/
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker

inductive Supported : NFormula → Prop where
  | equal (a b : ATerm) : Supported (.equal a b)
  | notEqual (a b : ATerm) : Supported (.neg (.equal a b))
  | notLess (k : Nat) (a b : ATerm)
      (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
      Supported (.neg (lessAt k a b))
  | conj {a b : NFormula} : Supported a → Supported b → Supported (.conj a b)
  | disj {a b : NFormula} : Supported a → Supported b → Supported (.disj a b)
  | existsReg (i : Nat) {body : NFormula} : Supported body → Supported (.existsReg i body)
  | bounded (i k : Nat) (bound : ATerm) {row : NFormula}
      (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
      Supported row → Supported (boundedAt i k bound row)

theorem supported_of_check (φ : NFormula) : traceSupported φ = true → Supported φ := by
  fun_induction traceSupported φ with
  | case1 a b => intro _; exact .equal a b
  | case2 a b ha hb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .conj (ha h.1) (hb h.2)
  | case3 a b ha hb =>
    intro h
    simp only [Bool.and_eq_true] at h
    exact .disj (ha h.1) (hb h.2)
  | case4 i body ih => intro h; exact .existsReg i (ih h)
  | case5 a b => intro _; exact .notEqual a b
  | case6 i k bound r s row ih =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_member_iff] at h
    obtain ⟨⟨⟨⟨⟨hr, hs⟩, hik⟩, hi⟩, hk⟩, hrow⟩ := h
    subst r; subst s
    exact .bounded i k bound hik hi hk (ih hrow)
  | case7 k a r b =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_member_iff] at h
    obtain ⟨⟨hr, ha⟩, hb⟩ := h
    subst r
    exact .notLess k a b ha hb
  | case8 => intro h; exact Bool.noConfusion h

theorem check_of_supported {φ : NFormula} (h : Supported φ) : traceSupported φ = true := by
  induction h with
  | equal a b => rfl
  | notEqual a b => rfl
  | notLess k a b ha hb =>
    simp [lessAt, traceSupported, (not_member_iff k _).2 ha, (not_member_iff k _).2 hb]
  | conj ha hb iha ihb => simp [traceSupported, iha, ihb]
  | disj ha hb iha ihb => simp [traceSupported, iha, ihb]
  | existsReg i h ih => exact ih
  | bounded i k bound hik hi hk h ih =>
    simp [boundedAt, lessAt, traceSupported, hik, (not_member_iff i _).2 hi,
      (not_member_iff k _).2 hk, ih]

theorem remove_append (i : Nat) (xs ys : List Nat) :
    removeRegister i (xs ++ ys) = removeRegister i xs ++ removeRegister i ys := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j = i <;> simp [removeRegister, h, ih]

theorem remove_absent (i : Nat) (xs : List Nat) (h : i ∉ xs) : removeRegister i xs = xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    have hji : j ≠ i := fun e => h ((mem_cons_iff _ _ _).2 (.inl e.symm))
    have hj : i ∉ js := fun hi => h ((mem_cons_iff _ _ _).2 (.inr hi))
    simp only [removeRegister, if_neg hji, ih hj]

theorem remove_idempotent (i : Nat) (xs : List Nat) :
    removeRegister i (removeRegister i xs) = removeRegister i xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j = i <;> simp [removeRegister, h, ih]

theorem remove_commute (i j : Nat) (xs : List Nat) :
    removeRegister i (removeRegister j xs) = removeRegister j (removeRegister i xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [removeRegister]

theorem termRegisters_substitute (i n : Nat) (a : ATerm) :
    termRegisters (substituteA i (.lit n) a) = removeRegister i (termRegisters a) := by
  induction a with
  | lit m => rfl
  | ref j =>
    by_cases h : j = i <;> simp [substituteA, termRegisters, removeRegister, h]
  | plus a b ha hb | times a b ha hb =>
    simp only [substituteA, termRegisters, ha, hb, remove_append]

theorem formulaRegisters_substitute (i n : Nat) (φ : NFormula) :
    formulaRegisters (substituteNFormula i n φ) = removeRegister i (formulaRegisters φ) := by
  induction φ with
  | equal a b =>
    simp only [substituteNFormula, formulaRegisters, termRegisters_substitute, remove_append]
  | conj a b ha hb | disj a b ha hb =>
    simp only [substituteNFormula, formulaRegisters, ha, hb, remove_append]
  | neg a ha => exact ha
  | existsReg j body ih =>
    by_cases h : j = i
    · subst j
      simp [substituteNFormula, formulaRegisters, remove_idempotent]
    · simp only [substituteNFormula, h, if_false, formulaRegisters, ih, remove_commute]

theorem substituteA_of_not_mem (i n : Nat) (a : ATerm)
    (hi : i ∉ termRegisters a) : substituteA i (.lit n) a = a := by
  induction a with
  | lit m => rfl
  | ref j =>
    have h : j ≠ i := fun e => hi (e ▸ List.Mem.head [])
    simp [substituteA, h]
  | plus a b ha hb | times a b ha hb =>
    simp only [termRegisters, List.mem_append, not_or] at hi
    simp only [substituteA, ha hi.1, hb hi.2]

theorem supported_substitute {φ : NFormula} (h : Supported φ) (j n : Nat) :
    Supported (substituteNFormula j n φ) := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb =>
    by_cases hkj : k = j
    · simpa [substituteNFormula, lessAt, hkj] using (Supported.notLess k a b ha hb)
    · have ha' : k ∉ termRegisters (substituteA j (.lit n) a) := by
        rw [termRegisters_substitute]
        exact fun hm => ha ((mem_removeRegister _ _ _).1 hm).2
      have hb' : k ∉ termRegisters (substituteA j (.lit n) b) := by
        rw [termRegisters_substitute]
        exact fun hm => hb ((mem_removeRegister _ _ _).1 hm).2
      simpa [substituteNFormula, lessAt, substituteA, hkj] using
        (Supported.notLess k (substituteA j (.lit n) a) (substituteA j (.lit n) b) ha' hb')
  | conj ha hb iha ihb => exact .conj iha ihb
  | disj ha hb iha ihb => exact .disj iha ihb
  | existsReg i h ih =>
    by_cases hij : i = j
    · simpa [substituteNFormula, hij] using (Supported.existsReg i h)
    · simpa [substituteNFormula, hij] using (Supported.existsReg i ih)
  | @bounded i k bound row hik hi hk h ih =>
    by_cases hij : i = j
    · simpa [substituteNFormula, boundedAt, hij] using
        (Supported.bounded i k bound hik hi hk h)
    · have hi' : i ∉ termRegisters (substituteA j (.lit n) bound) := by
        rw [termRegisters_substitute]
        exact fun hm => hi ((mem_removeRegister _ _ _).1 hm).2
      have hk' : k ∉ termRegisters (substituteA j (.lit n) bound) := by
        rw [termRegisters_substitute]
        exact fun hm => hk ((mem_removeRegister _ _ _).1 hm).2
      by_cases hkj : k = j
      · have hsub : substituteA j (.lit n) bound = bound := by
          exact substituteA_of_not_mem j n bound (hkj ▸ hk)
        simpa [substituteNFormula, boundedAt, lessAt, substituteA, hij, hkj, hsub] using
          (Supported.bounded i k bound hik hi hk ih)
      · simpa [substituteNFormula, boundedAt, lessAt, substituteA, hij, hkj] using
          (Supported.bounded i k (substituteA j (.lit n) bound) hik hi' hk' ih)

def formulaNodes : NFormula → Nat
  | .equal _ _ => 1
  | .conj a b => formulaNodes a + formulaNodes b + 1
  | .disj a b => formulaNodes a + formulaNodes b + 1
  | .neg a => formulaNodes a + 1
  | .existsReg _ a => formulaNodes a + 1

theorem formulaNodes_substitute (i n : Nat) (φ : NFormula) :
    formulaNodes (substituteNFormula i n φ) = formulaNodes φ := by
  induction φ with
  | equal a b => rfl
  | conj a b ha hb | disj a b ha hb => simp [substituteNFormula, formulaNodes, ha, hb]
  | neg a ha => simp [substituteNFormula, formulaNodes, ha]
  | existsReg j body ih =>
    by_cases h : j = i <;> simp [substituteNFormula, formulaNodes, h, ih]

theorem closedValue_of_registers_nil (ρ : Nat → Nat) (a : ATerm)
    (h : termRegisters a = []) : closedValue a = some (evalNumber ρ a) := by
  induction a with
  | lit n => rfl
  | ref i => simp [termRegisters] at h
  | plus a b ha hb | times a b ha hb =>
    simp only [termRegisters, List.append_eq_nil_iff] at h
    simp [closedValue, evalNumber, ha h.1, hb h.2]

/-- Closed order leaves are checked by the structural implementation. -/
theorem infer_closed_of_values (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n) (hle : n ≤ m) :
    ConstructiveTraceChecker.infer (.closedNotLess k a b) = some (.neg (lessAt k a b)) := by
  change (do
    let m ← closedValue a
    let n ← closedValue b
    if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = _
  rw [ha, hb]
  exact if_pos hle

/-- Finite witnesses are assembled by induction, for arbitrary starting index.
No choice of an infinite family of proof trees is required. -/
theorem children_from_derivations (i : Nat) (row : NFormula) (start count : Nat)
    (h : ∀ j, j < count → ∃ p : TraceProof,
      ConstructiveTraceChecker.infer p = some (substituteNFormula i (start+j) row)) :
    ∃ ps : List TraceProof, ps.length = count ∧
      ConstructiveTraceChecker.checkChildren i row start ps = true := by
  induction count generalizing start with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ count ih =>
    obtain ⟨p, hp⟩ := h 0 (Nat.zero_lt_succ count)
    have tail : ∀ j, j < count → ∃ p : TraceProof,
        ConstructiveTraceChecker.infer p = some (substituteNFormula i ((start+1)+j) row) := by
      intro j hj
      obtain ⟨q, hq⟩ := h (j+1) (Nat.succ_lt_succ hj)
      have e : start+(j+1) = (start+1)+j :=
        (congrArg (fun n => start+n) (Nat.add_comm j 1)).trans (Nat.add_assoc start 1 j).symm
      exact ⟨q, e ▸ hq⟩
    obtain ⟨ps, hlen, hps⟩ := ih (start+1) tail
    refine ⟨p::ps, congrArg Nat.succ hlen, ?_⟩
    have hp' : ConstructiveTraceChecker.infer p = some (substituteNFormula i start row) := hp
    have hd : decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) = true :=
      decide_eq_true hp'
    change (decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) &&
      ConstructiveTraceChecker.checkChildren i row (start+1) ps) = true
    exact (congrArg (fun v => v && ConstructiveTraceChecker.checkChildren i row (start+1) ps) hd).trans hps

theorem derivation (φ : NFormula) (hs : Supported φ)
    (hclosed : formulaRegisters φ = []) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ := by
  classical
  suffices h : ∀ N φ, formulaNodes φ = N → Supported φ →
      formulaRegisters φ = [] → numberFormula ρ φ →
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ from
    h (formulaNodes φ) φ rfl hs hclosed htrue
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro φ hn hs hc ht
    cases hs with
    | equal a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = [] ∧ termRegisters b = [] := by
        simpa only [formulaRegisters, List.append_eq_nil_iff] using hc
      have va := closedValue_of_registers_nil ρ a ha
      have vb := closedValue_of_registers_nil ρ b hb
      change evalNumber ρ a = evalNumber ρ b at ht
      refine ⟨.base (.eq (.closed (a, b))), ?_⟩
      simp [ConstructiveTraceChecker.infer_base, inferNProofConstructive, inferAProofConstructive, checkClosedConstructive, OptionLeafCore.checkEq, OptionLeafCore.checkPair, va, vb, ht]
    | notEqual a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = [] ∧ termRegisters b = [] := by
        simpa only [formulaRegisters, List.append_eq_nil_iff] using hc
      have va := closedValue_of_registers_nil ρ a ha
      have vb := closedValue_of_registers_nil ρ b hb
      change evalNumber ρ a ≠ evalNumber ρ b at ht
      refine ⟨.base (.neqClosed a b), ?_⟩
      simp [ConstructiveTraceChecker.infer_base, inferNProofConstructive, checkClosedNeConstructive, OptionLeafCore.checkNe, OptionLeafCore.checkPair, va, vb, ht]
    | notLess k a b ha hb =>
      have hc' : termRegisters a ++ termRegisters b = [] := by
        simpa [formulaRegisters, lessAt, termRegisters, remove_append,
          remove_absent k _ ha, remove_absent k _ hb, removeRegister] using hc
      obtain ⟨ca, cb⟩ := List.append_eq_nil_iff.mp hc'
      have va := closedValue_of_registers_nil ρ a ca
      have vb := closedValue_of_registers_nil ρ b cb
      have hle : evalNumber ρ b ≤ evalNumber ρ a := by
        have hnlt : ¬ evalNumber ρ a < evalNumber ρ b :=
          fun hlt => ht ((number_lessAt_closed ρ k a b _ _ va vb).2 hlt)
        omega
      exact ⟨.closedNotLess k a b, infer_closed_of_values k a b _ _ va vb hle⟩
    | @conj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = [] ∧ formulaRegisters b = [] := by
        simpa only [formulaRegisters, List.append_eq_nil_iff] using hc
      obtain ⟨pa, hpa⟩ := ih (formulaNodes a) (by simp [formulaNodes] at hn; omega)
        a rfl ha ca ht.1
      obtain ⟨pb, hpb⟩ := ih (formulaNodes b) (by simp [formulaNodes] at hn; omega)
        b rfl hb cb ht.2
      exact ⟨.conj pa pb, by simp [ConstructiveTraceChecker.infer_conj, hpa, hpb]⟩
    | @disj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = [] ∧ formulaRegisters b = [] := by
        simpa only [formulaRegisters, List.append_eq_nil_iff] using hc
      cases ht with
      | inl ht =>
        obtain ⟨pa, hpa⟩ := ih (formulaNodes a) (by simp [formulaNodes] at hn; omega)
          a rfl ha ca ht
        exact ⟨.disjLeft pa b, by simp [ConstructiveTraceChecker.infer_left, hpa]⟩
      | inr ht =>
        obtain ⟨pb, hpb⟩ := ih (formulaNodes b) (by simp [formulaNodes] at hn; omega)
          b rfl hb cb ht
        exact ⟨.disjRight a pb, by simp [ConstructiveTraceChecker.infer_right, hpb]⟩
    | @existsReg i body hs =>
      obtain ⟨n, ht⟩ := ht
      have cs : formulaRegisters (substituteNFormula i n body) = [] := by
        rw [formulaRegisters_substitute]
        exact hc
      have ts : numberFormula ρ (substituteNFormula i n body) :=
        (ConstructiveSoundness.formula_substitution ρ i n body).2 ht
      obtain ⟨p, hp⟩ := ih (formulaNodes (substituteNFormula i n body))
        (by rw [formulaNodes_substitute]; simp [formulaNodes] at hn; omega)
        _ rfl (supported_substitute hs i n) cs ts
      exact ⟨.existsIntro i n body p, by simp [ConstructiveTraceChecker.infer_exists, hp]⟩
    | @bounded i k bound row hik hi hk hs =>
      have hc' : termRegisters bound ++ removeRegister i (formulaRegisters row) = [] := by
        simpa [boundedAt, lessAt, formulaRegisters, termRegisters, remove_append,
          remove_absent i _ hi, remove_absent k _ hk, removeRegister,
          hik, Ne.symm hik] using hc
      obtain ⟨cb, cr⟩ := List.append_eq_nil_iff.mp hc'
      let B := evalNumber ρ bound
      have hb : closedValue bound = some B := closedValue_of_registers_nil ρ bound cb
      have hall := (number_boundedAt ρ i k bound row B hb hik).1 ht
      have hchildren : ∀ j, j < B + 1 → ∃ p : TraceProof,
          ConstructiveTraceChecker.infer p = some (substituteNFormula i j row) := by
        intro j hj
        have cs : formulaRegisters (substituteNFormula i j row) = [] := by
          rw [formulaRegisters_substitute]
          exact cr
        have ts : numberFormula ρ (substituteNFormula i j row) :=
          (ConstructiveSoundness.formula_substitution ρ i j row).2 (hall j (Nat.le_of_lt_succ hj))
        apply ih (formulaNodes (substituteNFormula i j row))
          (by rw [formulaNodes_substitute]; simp [boundedAt, lessAt, formulaNodes] at hn; omega)
          _ rfl (supported_substitute hs i j) cs ts
      obtain ⟨children, hlength, hchecked⟩ := children_from_derivations i row 0 (B+1)
        (by simpa only [Nat.zero_add] using hchildren)
      refine ⟨.bounded i k bound row children, ?_⟩
      rw [ConstructiveTraceChecker.infer_bounded, hb]
      change (if k ≠ i ∧ children.length = B+1 ∧
        ConstructiveTraceChecker.checkChildren i row 0 children = true then
        some (boundedAt i k bound row) else none) = _
      exact if_pos ⟨hik, hlength, hchecked⟩

/-- Direct completeness with constructive closedness/recognition data, all original
recognized shapes and arbitrary bounded rows. Truth remains a metatheorem premise. -/
theorem complete (φ : NFormula) (hclosed : formulaClosed φ = true)
    (hsupported : traceSupported φ = true) (ρ : Nat → Nat) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ := by
  have hc : formulaRegisters φ = [] := by
    cases hr : formulaRegisters φ <;> simp_all [formulaClosed]
  exact derivation φ (supported_of_check φ hsupported) hc ρ htrue

end Concise.ConstructiveScope
