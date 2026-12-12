import Drk.Papers.Logicality.ArithmeticCoding

/-! Explicit finite arithmetic proof objects and executable checking.
Each accepted rule is proved sound in the native section interpretation, with
no assumed truth, proof status, axiom set or external model. The initial rules
are equality, closed numeral calculation, addition commutativity, congruence,
transitivity and native substitution. This is an equational arithmetic calculus,
not yet a quantified arithmetic theory or an internal arithmetized proof predicate. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Ground calculations are checked by executable natural arithmetic; their
meaning was identified with native operations in denoteA_closedValue. -/
def checkClosed (e : Equation) : Bool :=
  match closedValue e.1, closedValue e.2 with
  | some m, some n => m == n
  | _, _ => false

theorem checkClosed_sound (compact : Bool) (e : Equation) (h : checkClosed e = true)
    (s : (datum compact).State) : ArithmeticHolds s e := by
  cases ha : closedValue e.1 with
  | none => simp [checkClosed, ha] at h
  | some m =>
    cases hb : closedValue e.2 with
    | none => simp [checkClosed, ha, hb] at h
    | some n =>
      have hm : m = n := by simpa [checkClosed, ha, hb] using h
      unfold ArithmeticHolds
      rw [denoteA_closedValue s e.1 m ha, denoteA_closedValue s e.2 n hb, hm]

inductive AProof where
  | refl (a : ATerm)
  | closed (e : Equation)
  | symm (p : AProof)
  | trans (p q : AProof)
  | plus (p q : AProof)
  | times (p q : AProof)
  | inst (i : ℕ) (a : ATerm) (p : AProof)
  | addComm (a b : ATerm)
  deriving DecidableEq, Repr

/-- Proof checking calculates a conclusion or rejects the object. Transitivity
must match the middle terms and closed calculations must actually evaluate. -/
def inferAProof : AProof → Option Equation
  | .refl a => some (a, a)
  | .closed e => if checkClosed e then some e else none
  | .symm p => do
    let e ← inferAProof p
    return (e.2, e.1)
  | .trans p q => do
    let e ← inferAProof p
    let f ← inferAProof q
    if e.2 = f.1 then some (e.1, f.2) else none
  | .plus p q => do
    let e ← inferAProof p
    let f ← inferAProof q
    return (.plus e.1 f.1, .plus e.2 f.2)
  | .times p q => do
    let e ← inferAProof p
    let f ← inferAProof q
    return (.times e.1 f.1, .times e.2 f.2)
  | .inst i a p => do
    let e ← inferAProof p
    return substituteEquation i a e
  | .addComm a b => some (.plus a b, .plus b a)

/-- Every accepted rule is justified by the native operations. Soundness holds
on every full candidate state; reproductive events additionally use the original
admission theorem. No propositional model or soundness field is supplied. -/
-- Review role: MAIN | Logicality.NativeArithmetic.inferAProof_sound
theorem inferAProof_sound (compact : Bool) (p : AProof) (e : Equation)
    (h : inferAProof p = some e) : ∀ s : (datum compact).State, ArithmeticHolds s e := by
  induction p generalizing e with
  | refl a =>
    have he : (a, a) = e := Option.some.inj h
    subst e
    intro s
    rfl
  | closed f =>
    by_cases hf : checkClosed f = true
    · have he : f = e := by simpa only [inferAProof, hf, ite_true, Option.some.injEq] using h
      subst e
      exact checkClosed_sound compact f hf
    · simp [inferAProof, hf] at h
  | symm p hp =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : (f.2, f.1) = e := by simpa [inferAProof, hf] using h
      subst e
      intro s
      exact (hp f hf s).symm
  | trans p q hp hq =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        by_cases hm : f.2 = g.1
        · have he : (f.1, g.2) = e := by simpa [inferAProof, hf, hg, hm] using h
          subst e
          intro s
          exact (hp f hf s).trans ((congrArg (denoteA s) hm).trans (hq g hg s))
        · simp [inferAProof, hf, hg, hm] at h
  | plus p q hp hq =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        have he : (ATerm.plus f.1 g.1, ATerm.plus f.2 g.2) = e := by
          simpa [inferAProof, hf, hg] using h
        subst e
        intro s
        exact congrArg₂ (· + ·) (hp f hf s) (hq g hg s)
  | times p q hp hq =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      cases hg : inferAProof q with
      | none => simp [inferAProof, hf, hg] at h
      | some g =>
        have he : (ATerm.times f.1 g.1, ATerm.times f.2 g.2) = e := by
          simpa [inferAProof, hf, hg] using h
        subst e
        intro s
        exact congrArg₂ sectionProduct (hp f hf s) (hq g hg s)
  | inst i a p hp =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : substituteEquation i a f = e := by simpa [inferAProof, hf] using h
      subst e
      intro s
      exact (arithmeticHolds_substitute s i a f).mpr (hp f hf (replaceArithmetic s i a))
  | addComm a b =>
    have he : (ATerm.plus a b, ATerm.plus b a) = e := Option.some.inj h
    subst e
    intro s
    exact add_comm (denoteA s a) (denoteA s b)

/-- Eight syntactic tags; recursive proof subcodes are smaller than the parent. -/
def encodeAProof : AProof → ℕ
  | .refl a => 8 * encodeATerm a
  | .closed e => 8 * encodeEquation e + 1
  | .symm p => 8 * encodeAProof p + 2
  | .trans p q => 8 * Nat.pair (encodeAProof p) (encodeAProof q) + 3
  | .plus p q => 8 * Nat.pair (encodeAProof p) (encodeAProof q) + 4
  | .times p q => 8 * Nat.pair (encodeAProof p) (encodeAProof q) + 5
  | .inst i a p => 8 * Nat.pair i (Nat.pair (encodeATerm a) (encodeAProof p)) + 6
  | .addComm a b => 8 * encodeEquation (a, b) + 7

def decodeAProof (n : ℕ) : Option AProof :=
  if n % 8 = 0 then do return .refl (← decodeATerm (n / 8))
  else if n % 8 = 1 then do return .closed (← decodeEquation (n / 8))
  else if n % 8 = 2 then do return .symm (← decodeAProof (n / 8))
  else if n % 8 = 3 then do
    let p ← decodeAProof (Nat.unpair (n / 8)).1
    let q ← decodeAProof (Nat.unpair (n / 8)).2
    return .trans p q
  else if n % 8 = 4 then do
    let p ← decodeAProof (Nat.unpair (n / 8)).1
    let q ← decodeAProof (Nat.unpair (n / 8)).2
    return .plus p q
  else if n % 8 = 5 then do
    let p ← decodeAProof (Nat.unpair (n / 8)).1
    let q ← decodeAProof (Nat.unpair (n / 8)).2
    return .times p q
  else if n % 8 = 6 then do
    let a ← decodeATerm (Nat.unpair (Nat.unpair (n / 8)).2).1
    let p ← decodeAProof (Nat.unpair (Nat.unpair (n / 8)).2).2
    return .inst (Nat.unpair (n / 8)).1 a p
  else if n % 8 = 7 then do
    let e ← decodeEquation (n / 8)
    return .addComm e.1 e.2
  else none
termination_by n
decreasing_by
  all_goals have hl := Nat.unpair_left_le (n / 8)
  all_goals have hr := Nat.unpair_right_le (n / 8)
  all_goals have hrr := Nat.unpair_right_le (Nat.unpair (n / 8)).2
  all_goals omega

theorem decode_encodeAProof (p : AProof) : decodeAProof (encodeAProof p) = some p := by
  induction p with
  | refl a => rw [encodeAProof, decodeAProof]; simp [decode_encodeATerm]
  | closed e =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, decode_encodeEquation]
  | symm p hp =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, hp]
  | trans p q hp hq =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, hp, hq]
  | plus p q hp hq =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, hp, hq]
  | times p q hp hq =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, hp, hq]
  | inst i a p hp =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, decode_encodeATerm, hp]
  | addComm a b =>
    rw [encodeAProof, decodeAProof]
    simp [Nat.add_mod, Nat.mul_add_div, decode_encodeEquation]

theorem encodeAProof_injective : Function.Injective encodeAProof := by
  intro p q h
  simpa only [decode_encodeAProof, Option.some.injEq] using congrArg decodeAProof h

/-- Check both the proof code and the claimed conclusion code. -/
def checkArithmeticProof (proofCode equationCode : ℕ) : Bool :=
  match decodeAProof proofCode, decodeEquation equationCode with
  | some p, some e => decide (inferAProof p = some e)
  | _, _ => false

theorem checkArithmeticProof_encode (p : AProof) (e : Equation) :
    checkArithmeticProof (encodeAProof p) (encodeEquation e) = true ↔
      inferAProof p = some e := by
  simp [checkArithmeticProof, decode_encodeAProof, decode_encodeEquation]

theorem checkArithmeticProof_iff (pCode eCode : ℕ) :
    checkArithmeticProof pCode eCode = true ↔
      ∃ p e, decodeAProof pCode = some p ∧ decodeEquation eCode = some e ∧
        inferAProof p = some e := by
  cases hp : decodeAProof pCode with
  | none => simp [checkArithmeticProof, hp]
  | some p =>
    cases he : decodeEquation eCode with
    | none => simp [checkArithmeticProof, hp, he]
    | some e => simp [checkArithmeticProof, hp, he]

/-- No premise about the meaning of the proof code is accepted. The checker
itself establishes decoding and the conclusion, whose native truth is derived. -/
-- Review role: MAIN | Logicality.NativeArithmetic.checkArithmeticProof_sound
theorem checkArithmeticProof_sound (compact : Bool) (pCode eCode : ℕ)
    (h : checkArithmeticProof pCode eCode = true) :
    ∃ e, decodeEquation eCode = some e ∧
      ∀ s : (datum compact).State, ArithmeticHolds s e := by
  cases hp : decodeAProof pCode with
  | none => simp [checkArithmeticProof, hp] at h
  | some p =>
    cases he : decodeEquation eCode with
    | none => simp [checkArithmeticProof, hp, he] at h
    | some e =>
      have hi : inferAProof p = some e := by simpa [checkArithmeticProof, hp, he] using h
      exact ⟨e, rfl, inferAProof_sound compact p e hi⟩

theorem inferAProof_numericalInstance (p : AProof) (e : Equation)
    (h : inferAProof p = some e) (i n : ℕ) :
    inferAProof (.inst i (.lit n) p) = some (substituteEquation i (.lit n) e) := by
  simp [inferAProof, h]

/-- Numerical substitution transforms BOTH the checked proof and its equation. -/
theorem checked_numericalInstance (p : AProof) (e : Equation)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) (i n : ℕ) :
    checkArithmeticProof (encodeAProof (.inst i (.lit n) p))
      (encodeEquation (substituteEquation i (.lit n) e)) = true := by
  apply (checkArithmeticProof_encode _ _).mpr
  exact inferAProof_numericalInstance p e ((checkArithmeticProof_encode p e).mp h) i n

theorem checked_selfInstance (p : AProof) (e : Equation)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) :
    checkArithmeticProof (encodeAProof (.inst 0 (.lit (encodeEquation e)) p))
      (encodeEquation (selfInstance e)) = true :=
  checked_numericalInstance p e h 0 (encodeEquation e)

/-- A purely numerical proof-code transformation. Its formula follows the
actual proof grammar; it does not query truth or assumed proof status. -/
def numericalProofCode (i proofCode n : ℕ) : ℕ :=
  8 * Nat.pair i (Nat.pair (4 * n) proofCode) + 6

theorem numericalProofCode_encode (i n : ℕ) (p : AProof) :
    numericalProofCode i (encodeAProof p) n = encodeAProof (.inst i (.lit n) p) := rfl

theorem decode_numericalProofCode (i n proofCode : ℕ) (p : AProof)
    (h : decodeAProof proofCode = some p) :
    decodeAProof (numericalProofCode i proofCode n) = some (.inst i (.lit n) p) := by
  have hLit : decodeATerm (4 * n) = some (.lit n) := decode_encodeATerm (.lit n)
  rw [numericalProofCode, decodeAProof]
  simp [Nat.add_mod, Nat.mul_add_div, hLit, h]

/-- Accepted raw proof/equation codes remain accepted after their coordinated
numerical substitution. No source-code canonicality premise is needed. -/
theorem checked_numericalCodes (i n pCode eCode : ℕ)
    (h : checkArithmeticProof pCode eCode = true) :
    ∃ outCode, numericalSubstitutionCode i eCode n = some outCode ∧
      checkArithmeticProof (numericalProofCode i pCode n) outCode = true := by
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff pCode eCode).mp h
  refine ⟨encodeEquation (substituteEquation i (.lit n) e), ?_, ?_⟩
  · simp [numericalSubstitutionCode, he]
  · rw [checkArithmeticProof, decode_numericalProofCode i n pCode p hp,
      decode_encodeEquation]
    simpa using inferAProof_numericalInstance p e hi i n

/-- Faithfulness of checked numeral equations follows from the native carrier,
without a consistency hypothesis. This concerns this equational calculus only. -/
theorem checked_literals_equal (pCode m n : ℕ)
    (h : checkArithmeticProof pCode (encodeEquation (.lit m, .lit n)) = true) : m = n := by
  obtain ⟨e, he, ht⟩ := checkArithmeticProof_sound false pCode _ h
  have he' : (ATerm.lit m, ATerm.lit n) = e := by
    simpa only [decode_encodeEquation, Option.some.injEq] using he
  subst e
  exact naturalSection_injective false (ht (separatingState false 0))

end Drk.Logicality.NativeArithmetic
