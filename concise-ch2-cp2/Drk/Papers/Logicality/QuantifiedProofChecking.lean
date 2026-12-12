import Drk.Papers.Logicality.FormulaScope
import Drk.Papers.Logicality.UniformProofTrace

/-! An executable, sound quantified calculus over the existing formula grammar.
Numeral substitution respects shadowing. Existential introduction accepts a proof
of the instantiated BODY, including arbitrary Boolean and quantified bodies.
Universal introduction is the usual generalization of a theorem with no open
assumptions. This specifies this calculus, not an identification with every
theory discussed in the paper. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Closed numeral replacement cannot capture a register. Stop at a binder for
the replaced register; descend under all other binders. -/
def substituteNFormula (i n : ℕ) : NFormula → NFormula
  | .equal a b => .equal (substituteA i (.lit n) a) (substituteA i (.lit n) b)
  | .conj a b => .conj (substituteNFormula i n a) (substituteNFormula i n b)
  | .disj a b => .disj (substituteNFormula i n a) (substituteNFormula i n b)
  | .neg a => .neg (substituteNFormula i n a)
  | .existsReg j body =>
      if j = i then .existsReg j body else .existsReg j (substituteNFormula i n body)

theorem evalNumber_substituteA (ρ : ℕ → ℕ) (i : ℕ) (a b : ATerm) :
    evalNumber ρ (substituteA i a b) =
      evalNumber (Function.update ρ i (evalNumber ρ a)) b := by
  induction b with
  | lit n => rfl
  | ref j => by_cases h : j = i <;> simp [substituteA, evalNumber, Function.update_apply, h]
  | plus b c hb hc | times b c hb hc => simp only [substituteA, evalNumber, hb, hc]

theorem number_substituteNFormula (ρ : ℕ → ℕ) (i n : ℕ) (φ : NFormula) :
    numberFormula ρ (substituteNFormula i n φ) ↔
      numberFormula (Function.update ρ i n) φ := by
  induction φ generalizing ρ with
  | equal a b => simp only [substituteNFormula, numberFormula, evalNumber_substituteA, evalNumber]
  | conj a b ha hb | disj a b ha hb => simp only [substituteNFormula, numberFormula, ha, hb]
  | neg a ha => exact not_congr (ha ρ)
  | existsReg j body ih =>
    by_cases h : j = i
    · subst j
      simp [substituteNFormula, numberFormula, Function.update_idem]
    · simp only [substituteNFormula, if_neg h, numberFormula, ih]
      apply exists_congr
      intro m
      rw [Function.update_comm h]

theorem inferAProof_sound_number (p : AProof) (e : Equation)
    (h : inferAProof p = some e) (ρ : ℕ → ℕ) :
    evalNumber ρ e.1 = evalNumber ρ e.2 := by
  induction p generalizing e ρ with
  | refl a => cases Option.some.inj h; rfl
  | closed f =>
    by_cases hc : checkClosed f = true
    · have he : f = e := by simpa [inferAProof, hc] using h
      subst e
      cases hl : closedValue f.1 <;> cases hr : closedValue f.2 <;>
        simp [checkClosed, hl, hr] at hc
      exact (evalNumber_closedValue ρ _ _ hl).trans
        (hc.trans (evalNumber_closedValue ρ _ _ hr).symm)
    · simp [inferAProof, hc] at h
  | symm p ih =>
    cases hp : inferAProof p with
    | none => simp [inferAProof, hp] at h
    | some f =>
      have he : (f.2, f.1) = e := by simpa [inferAProof, hp] using h
      subst e
      exact (ih f hp ρ).symm
  | trans p q ihp ihq =>
    cases hp : inferAProof p <;> cases hq : inferAProof q <;>
      simp [inferAProof, hp, hq] at h
    obtain ⟨hm, rfl⟩ := h
    exact (ihp _ hp ρ).trans (by simpa only [hm] using ihq _ hq ρ)
  | plus p q ihp ihq | times p q ihp ihq =>
    cases hp : inferAProof p <;> cases hq : inferAProof q <;>
      simp [inferAProof, hp, hq] at h
    cases h
    simp only [evalNumber, ihp _ hp ρ, ihq _ hq ρ]
  | inst i a p ih =>
    cases hp : inferAProof p with
    | none => simp [inferAProof, hp] at h
    | some f =>
      have he : substituteEquation i a f = e := by simpa [inferAProof, hp] using h
      subst e
      simp only [substituteEquation, evalNumber_substituteA]
      exact ih f hp _
  | addComm a b => cases Option.some.inj h; exact Nat.add_comm _ _

inductive NProof where
  | eq (p : AProof)
  | neqClosed (a b : ATerm)
  | conj (p q : NProof)
  | disjLeft (p : NProof) (ψ : NFormula)
  | disjRight (φ : NFormula) (q : NProof)
  | existsIntro (i n : ℕ) (body : NFormula) (p : NProof)
  | allIntro (i : ℕ) (p : NProof)
  deriving DecidableEq, Repr

def checkClosedNe (a b : ATerm) : Bool :=
  match closedValue a, closedValue b with
  | some m, some n => decide (m ≠ n)
  | _, _ => false

def inferNProof : NProof → Option NFormula
  | .eq p => do let e ← inferAProof p; return .equal e.1 e.2
  | .neqClosed a b => if checkClosedNe a b then some (.neg (.equal a b)) else none
  | .conj p q => do return .conj (← inferNProof p) (← inferNProof q)
  | .disjLeft p ψ => do return .disj (← inferNProof p) ψ
  | .disjRight φ q => do return .disj φ (← inferNProof q)
  | .existsIntro i n body p => do
      let φ ← inferNProof p
      if φ = substituteNFormula i n body then some (.existsReg i body) else none
  | .allIntro i p => do return .neg (.existsReg i (.neg (← inferNProof p)))

theorem inferNProof_sound_number (p : NProof) (φ : NFormula)
    (h : inferNProof p = some φ) (ρ : ℕ → ℕ) : numberFormula ρ φ := by
  induction p generalizing φ ρ with
  | eq p =>
    cases hp : inferAProof p with
    | none => simp [inferNProof, hp] at h
    | some e =>
      have he : NFormula.equal e.1 e.2 = φ := by simpa [inferNProof, hp] using h
      subst φ
      exact inferAProof_sound_number p e hp ρ
  | neqClosed a b =>
    by_cases hc : checkClosedNe a b = true
    · have he : NFormula.neg (.equal a b) = φ := by simpa [inferNProof, hc] using h
      subst φ
      cases ha : closedValue a <;> cases hb : closedValue b <;>
        simp [checkClosedNe, ha, hb] at hc
      simpa only [numberFormula, evalNumber_closedValue ρ _ _ ha,
        evalNumber_closedValue ρ _ _ hb] using hc
    · simp [inferNProof, hc] at h
  | conj p q ihp ihq =>
    cases hp : inferNProof p <;> cases hq : inferNProof q <;>
      simp [inferNProof, hp, hq] at h
    subst φ
    exact ⟨ihp _ hp ρ, ihq _ hq ρ⟩
  | disjLeft p ψ ih =>
    cases hp : inferNProof p <;> simp [inferNProof, hp] at h
    subst φ
    exact Or.inl (ih _ hp ρ)
  | disjRight ψ q ih =>
    cases hq : inferNProof q <;> simp [inferNProof, hq] at h
    subst φ
    exact Or.inr (ih _ hq ρ)
  | existsIntro i n body p ih =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by simpa [inferNProof, hp, hs] using h
        subst φ
        exact ⟨n, (number_substituteNFormula ρ i n body).1 (by simpa only [← hs] using ih ψ hp ρ)⟩
      · simp [inferNProof, hp, hs] at h
  | allIntro i p ih =>
    cases hp : inferNProof p <;> simp [inferNProof, hp] at h
    subst φ
    rintro ⟨n, hn⟩
    exact hn (ih _ hp (Function.update ρ i n))

theorem inferNProof_sound {compact : Bool} (s : (datum compact).State)
    (p : NProof) (φ : NFormula) (h : inferNProof p = some φ) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) φ :=
  (nativeFormula_prepare s ρ φ).2 (inferNProof_sound_number p φ h ρ)

/-- Seven occupied tags. Every recursive proof is strictly smaller. -/
def encodeNProof : NProof → ℕ
  | .eq p => 7 * encodeAProof p
  | .neqClosed a b => 7 * encodeEquation (a, b) + 1
  | .conj p q => 7 * Nat.pair (encodeNProof p) (encodeNProof q) + 2
  | .disjLeft p ψ => 7 * Nat.pair (encodeNProof p) (encodeNFormula ψ) + 3
  | .disjRight φ q => 7 * Nat.pair (encodeNFormula φ) (encodeNProof q) + 4
  | .existsIntro i n body p =>
      7 * Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeNProof p))) + 5
  | .allIntro i p => 7 * Nat.pair i (encodeNProof p) + 6

def decodeNProof (n : ℕ) : Option NProof :=
  if n % 7 = 0 then do return .eq (← decodeAProof (n / 7))
  else if n % 7 = 1 then do
    let e ← decodeEquation (n / 7); return .neqClosed e.1 e.2
  else if n % 7 = 2 then do
    return .conj (← decodeNProof (n / 7).unpair.1) (← decodeNProof (n / 7).unpair.2)
  else if n % 7 = 3 then do
    return .disjLeft (← decodeNProof (n / 7).unpair.1) (← decodeNFormula (n / 7).unpair.2)
  else if n % 7 = 4 then do
    return .disjRight (← decodeNFormula (n / 7).unpair.1) (← decodeNProof (n / 7).unpair.2)
  else if n % 7 = 5 then do
    return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
      (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
      (← decodeNProof (n / 7).unpair.2.unpair.2.unpair.2)
  else if n % 7 = 6 then do
    return .allIntro (n / 7).unpair.1 (← decodeNProof (n / 7).unpair.2)
  else none
termination_by n
decreasing_by
  all_goals have hl := Nat.unpair_left_le (n / 7)
  all_goals have hr := Nat.unpair_right_le (n / 7)
  all_goals have hrr := Nat.unpair_right_le (n / 7).unpair.2
  all_goals have hrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2
  all_goals omega

theorem decode_encodeNProof (p : NProof) : decodeNProof (encodeNProof p) = some p := by
  induction p <;> rw [encodeNProof, decodeNProof] <;>
    simp_all [Nat.add_mod, Nat.mul_add_div, decode_encodeAProof,
      decode_encodeEquation, decode_encodeNFormula]

theorem encodeNProof_injective : Function.Injective encodeNProof := by
  intro p q h
  simpa only [decode_encodeNProof, Option.some.injEq] using congrArg decodeNProof h

theorem encodeNProof_surjective : Function.Surjective encodeNProof := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Nat.mod_add_div n 7
    have hm := Nat.mod_lt n (by decide : 0 < 7)
    by_cases h0 : n % 7 = 0
    · obtain ⟨p, hp⟩ := encodeAProof_surjective (n / 7)
      exact ⟨.eq p, by simp only [encodeNProof, hp]; omega⟩
    have hdiv : n / 7 < n := by omega
    have hl : (n / 7).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hdiv
    have hr : (n / 7).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hdiv
    by_cases h1 : n % 7 = 1
    · obtain ⟨e, he⟩ := encodeEquation_surjective (n / 7)
      exact ⟨.neqClosed e.1 e.2, by change 7 * encodeEquation e + 1 = n; rw [he]; omega⟩
    by_cases h2 : n % 7 = 2
    · obtain ⟨p, hp⟩ := ih _ hl
      obtain ⟨q, hq⟩ := ih _ hr
      exact ⟨.conj p q, by rw [encodeNProof, hp, hq, Nat.pair_unpair]; omega⟩
    by_cases h3 : n % 7 = 3
    · obtain ⟨p, hp⟩ := ih _ hl
      obtain ⟨φ, hf⟩ := encodeNFormula_surjective (n / 7).unpair.2
      exact ⟨.disjLeft p φ, by rw [encodeNProof, hp, hf, Nat.pair_unpair]; omega⟩
    by_cases h4 : n % 7 = 4
    · obtain ⟨φ, hf⟩ := encodeNFormula_surjective (n / 7).unpair.1
      obtain ⟨p, hp⟩ := ih _ hr
      exact ⟨.disjRight φ p, by rw [encodeNProof, hf, hp, Nat.pair_unpair]; omega⟩
    by_cases h5 : n % 7 = 5
    · have hrr := Nat.unpair_right_le (n / 7).unpair.2
      have hrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2
      obtain ⟨p, hp⟩ := ih (n / 7).unpair.2.unpair.2.unpair.2 (by omega)
      obtain ⟨φ, hf⟩ := encodeNFormula_surjective (n / 7).unpair.2.unpair.2.unpair.1
      refine ⟨.existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1 φ p, ?_⟩
      rw [encodeNProof, hf, hp, Nat.pair_unpair, Nat.pair_unpair, Nat.pair_unpair]
      omega
    · obtain ⟨p, hp⟩ := ih _ hr
      exact ⟨.allIntro (n / 7).unpair.1 p, by rw [encodeNProof, hp, Nat.pair_unpair]; omega⟩

theorem encode_decodeNProof (n : ℕ) (p : NProof) (h : decodeNProof n = some p) :
    encodeNProof p = n := by
  obtain ⟨q, rfl⟩ := encodeNProof_surjective n
  have he : q = p := by simpa only [decode_encodeNProof, Option.some.injEq] using h
  subst p
  rfl

def checkNProof (proofCode formulaCode : ℕ) : Bool :=
  match decodeNProof proofCode, decodeNFormula formulaCode with
  | some p, some φ => decide (inferNProof p = some φ)
  | _, _ => false

theorem checkNProof_encode (p : NProof) (φ : NFormula) :
    checkNProof (encodeNProof p) (encodeNFormula φ) = true ↔ inferNProof p = some φ := by
  simp [checkNProof, decode_encodeNProof, decode_encodeNFormula]

theorem checkNProof_iff (pCode fCode : ℕ) :
    checkNProof pCode fCode = true ↔
      ∃ p φ, decodeNProof pCode = some p ∧ decodeNFormula fCode = some φ ∧
        inferNProof p = some φ := by
  cases hp : decodeNProof pCode <;> cases hf : decodeNFormula fCode <;>
    simp [checkNProof, hp, hf]

theorem checkNProof_sound_number (pCode : ℕ) (φ : NFormula)
    (h : checkNProof pCode (encodeNFormula φ) = true) (ρ : ℕ → ℕ) :
    numberFormula ρ φ := by
  obtain ⟨p, ψ, _, hd, hi⟩ := (checkNProof_iff _ _).1 h
  have he : φ = ψ := by simpa only [decode_encodeNFormula, Option.some.injEq] using hd
  subst ψ
  exact inferNProof_sound_number p φ hi ρ

theorem checkNProof_sound {compact : Bool} (s : (datum compact).State)
    (pCode : ℕ) (φ : NFormula) (h : checkNProof pCode (encodeNFormula φ) = true)
    (ρ : ℕ → ℕ) : NativeFormula (prepareRegisters s ρ) φ :=
  (nativeFormula_prepare s ρ φ).2 (checkNProof_sound_number pCode φ h ρ)

/-- The diagonal's exact existential/conjunction wrapper is a DERIVED rule.
The premise proves the numeral-instantiated formula, not universal validity. -/
def NProof.bindNumeralIntro (i n : ℕ) (φ : NFormula) (p : NProof) : NProof :=
  .existsIntro i n (.conj (.equal (.ref i) (.lit n)) φ)
    (.conj (.eq (.refl (.lit n))) p)

theorem inferNProof_bindNumeralIntro (i n : ℕ) (φ : NFormula) (p : NProof)
    (h : inferNProof p = some (substituteNFormula i n φ)) :
    inferNProof (.bindNumeralIntro i n φ p) = some (bindNumeral i n φ) := by
  simp [NProof.bindNumeralIntro, inferNProof, inferAProof, h, substituteNFormula,
    substituteA, bindNumeral]

theorem checked_substZero_example :
    checkNProof
      (encodeNProof (.bindNumeralIntro 0 7 (.equal (.ref 0) (.lit 7)) (.eq (.refl (.lit 7)))))
      (encodeNFormula (substZeroFormula 7 (.equal (.ref 0) (.lit 7)))) = true :=
  (checkNProof_encode _ _).2 (inferNProof_bindNumeralIntro 0 7 _ _ rfl)

end Drk.Logicality.NativeArithmetic
