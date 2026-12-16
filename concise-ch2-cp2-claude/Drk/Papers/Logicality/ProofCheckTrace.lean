import Drk.Papers.Logicality.CheckerClauses

/-! Finite recursive execution traces for the EXISTING arithmetic proof checker.
Trace constructors expand closed calculation and every proof rule; equivalence to
`inferAProof` is proved in both directions. Arithmetic local clause formulas use
only the existing equality/addition/multiplication/quantifier syntax. The finite
trace relation below is not itself an `NFormula` atom, and no claim of a uniform
arithmetized proof predicate or a Godel fixed point is made here. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- A finite closed-arithmetic calculation. References have no calculation rule. -/
inductive ClosedValueTrace : ATerm → ℕ → Prop
  | lit (n : ℕ) : ClosedValueTrace (.lit n) n
  | plus {a b m n} : ClosedValueTrace a m → ClosedValueTrace b n →
      ClosedValueTrace (.plus a b) (m + n)
  | times {a b m n} : ClosedValueTrace a m → ClosedValueTrace b n →
      ClosedValueTrace (.times a b) (m * n)

theorem closedValueTrace_sound {a : ATerm} {n : ℕ} (h : ClosedValueTrace a n) :
    closedValue a = some n := by
  induction h with
  | lit n => rfl
  | plus _ _ ha hb | times _ _ ha hb => simp [closedValue, ha, hb]

theorem closedValueTrace_complete (a : ATerm) (n : ℕ)
    (h : closedValue a = some n) : ClosedValueTrace a n := by
  induction a generalizing n with
  | lit m => have hm : m = n := Option.some.inj h; subst n; exact .lit m
  | ref i => simp [closedValue] at h
  | plus a b ha hb =>
    cases hx : closedValue a with
    | none => simp [closedValue, hx] at h
    | some x =>
      cases hy : closedValue b with
      | none => simp [closedValue, hx, hy] at h
      | some y =>
        have hn : x + y = n := by simpa [closedValue, hx, hy] using h
        subst n
        exact .plus (ha x hx) (hb y hy)
  | times a b ha hb =>
    cases hx : closedValue a with
    | none => simp [closedValue, hx] at h
    | some x =>
      cases hy : closedValue b with
      | none => simp [closedValue, hx, hy] at h
      | some y =>
        have hn : x * y = n := by simpa [closedValue, hx, hy] using h
        subst n
        exact .times (ha x hx) (hb y hy)

theorem closedValueTrace_iff (a : ATerm) (n : ℕ) :
    ClosedValueTrace a n ↔ closedValue a = some n :=
  ⟨closedValueTrace_sound, closedValueTrace_complete a n⟩

theorem checkClosed_iff_trace (e : Equation) :
    checkClosed e = true ↔ ∃ n, ClosedValueTrace e.1 n ∧ ClosedValueTrace e.2 n := by
  constructor
  · intro h
    cases ha : closedValue e.1 with
    | none => simp [checkClosed, ha] at h
    | some m =>
      cases hb : closedValue e.2 with
      | none => simp [checkClosed, ha, hb] at h
      | some n =>
        have hm : m = n := by simpa [checkClosed, ha, hb] using h
        subst n
        exact ⟨m, closedValueTrace_complete _ _ ha, closedValueTrace_complete _ _ hb⟩
  · rintro ⟨n, ha, hb⟩
    simp [checkClosed, closedValueTrace_sound ha, closedValueTrace_sound hb]

/-- Exact recursive successful runs. In transitivity the middle syntax is the
same term, not merely equal denotation. Instantiation uses the existing syntactic
substitution, whose recursive arithmetic trace is developed separately. -/
inductive ProofInferenceTrace : AProof → Equation → Prop
  | refl (a : ATerm) : ProofInferenceTrace (.refl a) (a, a)
  | closed {a b : ATerm} {n : ℕ} : ClosedValueTrace a n → ClosedValueTrace b n →
      ProofInferenceTrace (.closed (a, b)) (a, b)
  | symm {p a b} : ProofInferenceTrace p (a, b) →
      ProofInferenceTrace (.symm p) (b, a)
  | trans {p q a b c} : ProofInferenceTrace p (a, b) → ProofInferenceTrace q (b, c) →
      ProofInferenceTrace (.trans p q) (a, c)
  | plus {p q a b c d} : ProofInferenceTrace p (a, b) → ProofInferenceTrace q (c, d) →
      ProofInferenceTrace (.plus p q) (.plus a c, .plus b d)
  | times {p q a b c d} : ProofInferenceTrace p (a, b) → ProofInferenceTrace q (c, d) →
      ProofInferenceTrace (.times p q) (.times a c, .times b d)
  | inst {p e} (i : ℕ) (a : ATerm) : ProofInferenceTrace p e →
      ProofInferenceTrace (.inst i a p) (substituteEquation i a e)
  | addComm (a b : ATerm) : ProofInferenceTrace (.addComm a b) (.plus a b, .plus b a)

theorem proofInferenceTrace_sound {p : AProof} {e : Equation}
    (h : ProofInferenceTrace p e) : inferAProof p = some e := by
  induction h with
  | refl a => rfl
  | closed ha hb =>
    simp [inferAProof, checkClosed, closedValueTrace_sound ha, closedValueTrace_sound hb]
  | symm _ ih => simp [inferAProof, ih]
  | trans _ _ hp hq | plus _ _ hp hq | times _ _ hp hq => simp [inferAProof, hp, hq]
  | inst i a _ ih => simp [inferAProof, ih]
  | addComm a b => rfl

theorem proofInferenceTrace_complete (p : AProof) (e : Equation)
    (h : inferAProof p = some e) : ProofInferenceTrace p e := by
  induction p generalizing e with
  | refl a =>
    have he : (a, a) = e := Option.some.inj h
    subst e
    exact .refl a
  | closed f =>
    by_cases hf : checkClosed f = true
    · have he : f = e := by simpa [inferAProof, hf] using h
      subst e
      obtain ⟨n, ha, hb⟩ := (checkClosed_iff_trace f).1 hf
      exact .closed ha hb
    · simp [inferAProof, hf] at h
  | symm p hp =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : (f.2, f.1) = e := by simpa [inferAProof, hf] using h
      subst e
      exact .symm (hp f hf)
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
          have hqt : ProofInferenceTrace q (f.2, g.2) := by rw [hm]; exact hq g hg
          exact .trans (hp f hf) hqt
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
        exact .plus (hp f hf) (hq g hg)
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
        exact .times (hp f hf) (hq g hg)
  | inst i a p hp =>
    cases hf : inferAProof p with
    | none => simp [inferAProof, hf] at h
    | some f =>
      have he : substituteEquation i a f = e := by simpa [inferAProof, hf] using h
      subst e
      exact .inst i a (hp f hf)
  | addComm a b =>
    have he : (ATerm.plus a b, ATerm.plus b a) = e := Option.some.inj h
    subst e
    exact .addComm a b

/-- Equivalence, not just soundness: every accepted execution has a finite trace. -/
-- Review role: MAIN | Logicality.NativeArithmetic.proofInferenceTrace_iff
theorem proofInferenceTrace_iff (p : AProof) (e : Equation) :
    ProofInferenceTrace p e ↔ inferAProof p = some e :=
  ⟨proofInferenceTrace_sound, proofInferenceTrace_complete p e⟩

theorem checkArithmeticProof_iff_trace (pCode eCode : ℕ) :
    checkArithmeticProof pCode eCode = true ↔
      ∃ p e, decodeAProof pCode = some p ∧ decodeEquation eCode = some e ∧
        ProofInferenceTrace p e := by
  simp only [checkArithmeticProof_iff, proofInferenceTrace_iff]

/-- The trace cannot accept a different conclusion for the same proof. -/
theorem proofInferenceTrace_unique {p : AProof} {e f : Equation}
    (he : ProofInferenceTrace p e) (hf : ProofInferenceTrace p f) : e = f :=
  Option.some.inj ((proofInferenceTrace_sound he).symm.trans (proofInferenceTrace_sound hf))

/-- Actual native meaning is inherited from the existing checker soundness proof. -/
theorem proofInferenceTrace_native {compact : Bool} (s : (datum compact).State)
    {p : AProof} {e : Equation} (h : ProofInferenceTrace p e) : ArithmeticHolds s e :=
  inferAProof_sound compact p e (proofInferenceTrace_sound h) s

/-- Every finite trace retains the same complete reproductive source and event. -/
theorem proofInferenceTrace_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) {p : AProof} {e : Equation}
    (h : ProofInferenceTrace p e) :
    (arithmeticDatum compact).Event (arithmeticPacket s e p)
      (arithmeticPacket ((datum compact).successor s) e p) ∧
    (arithmeticPacket s e p).content (.inr 4) = 0 ∧
    (arithmeticPacket ((datum compact).successor s) e p).content (.inr 4) = 0 :=
  checked_arithmetic_reproduction s hs e p
    ((checkArithmeticProof_encode p e).2 (proofInferenceTrace_sound h))

/-- Shared row layout: 0/1 are the parent proof/equation codes; 2/3 and
4/5 are child proof/equation codes; 6,7,8,9 are constituent term codes;
10,11,12,13,14 are arithmetic intermediate values. A later finite-table formula
must quantify these fields and require earlier child rows. These formulas alone
do not assert that a child proof was accepted. -/
def binaryProofRowFormula (tag : ℕ) : NFormula :=
  .conj (pairFormula (.ref 2) (.ref 4) (.ref 10))
    (.equal (.ref 0) (.plus (.times (.lit 8) (.ref 10)) (.lit tag)))

theorem number_binaryProofRowFormula (ρ : ℕ → ℕ) (tag : ℕ) :
    numberFormula ρ (binaryProofRowFormula tag) ↔
      ρ 10 = Nat.pair (ρ 2) (ρ 4) ∧ ρ 0 = 8 * ρ 10 + tag := by
  simp only [binaryProofRowFormula, numberFormula, number_pairFormula, evalNumber]

/-- Symmetry checks the child and parent equation code with their endpoints
swapped, rather than merely preserving truth. -/
def symmetryRowFormula : NFormula :=
  .conj (.equal (.ref 0) (.plus (.times (.lit 8) (.ref 2)) (.lit 2)))
    (.conj (pairFormula (.ref 6) (.ref 7) (.ref 3))
      (pairFormula (.ref 7) (.ref 6) (.ref 1)))

theorem number_symmetryRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ symmetryRowFormula ↔
      ρ 0 = 8 * ρ 2 + 2 ∧ ρ 3 = Nat.pair (ρ 6) (ρ 7) ∧
        ρ 1 = Nat.pair (ρ 7) (ρ 6) := by
  simp only [symmetryRowFormula, numberFormula, number_pairFormula, evalNumber]

/-- The SAME middle term code occurs in both child equations. Since the current
term encoding is injective, this is exact syntactic equality, as inferAProof
requires; semantic equality of middle terms is insufficient. -/
def transitivityRowFormula : NFormula :=
  .conj (binaryProofRowFormula 3)
    (.conj (pairFormula (.ref 6) (.ref 7) (.ref 3))
      (.conj (pairFormula (.ref 7) (.ref 8) (.ref 5))
        (pairFormula (.ref 6) (.ref 8) (.ref 1))))

theorem number_transitivityRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ transitivityRowFormula ↔
      (ρ 10 = Nat.pair (ρ 2) (ρ 4) ∧ ρ 0 = 8 * ρ 10 + 3) ∧
      ρ 3 = Nat.pair (ρ 6) (ρ 7) ∧ ρ 5 = Nat.pair (ρ 7) (ρ 8) ∧
        ρ 1 = Nat.pair (ρ 6) (ρ 8) := by
  simp only [transitivityRowFormula, numberFormula, number_binaryProofRowFormula,
    number_pairFormula, evalNumber]

/-- Congruence contains the actual constructor tags for the resulting terms
and proof, together with every intermediate pairing graph. -/
def congruenceRowFormula (termTag proofTag : ℕ) : NFormula :=
  .conj (binaryProofRowFormula proofTag)
    (.conj (pairFormula (.ref 6) (.ref 7) (.ref 3))
      (.conj (pairFormula (.ref 8) (.ref 9) (.ref 5))
        (.conj (pairFormula (.ref 6) (.ref 8) (.ref 11))
          (.conj (pairFormula (.ref 7) (.ref 9) (.ref 12))
            (.conj (.equal (.ref 13) (.plus (.times (.lit 4) (.ref 11)) (.lit termTag)))
              (.conj (.equal (.ref 14) (.plus (.times (.lit 4) (.ref 12)) (.lit termTag)))
                (pairFormula (.ref 13) (.ref 14) (.ref 1))))))))

theorem number_congruenceRowFormula (ρ : ℕ → ℕ) (termTag proofTag : ℕ) :
    numberFormula ρ (congruenceRowFormula termTag proofTag) ↔
      (ρ 10 = Nat.pair (ρ 2) (ρ 4) ∧ ρ 0 = 8 * ρ 10 + proofTag) ∧
      ρ 3 = Nat.pair (ρ 6) (ρ 7) ∧ ρ 5 = Nat.pair (ρ 8) (ρ 9) ∧
      ρ 11 = Nat.pair (ρ 6) (ρ 8) ∧ ρ 12 = Nat.pair (ρ 7) (ρ 9) ∧
      ρ 13 = 4 * ρ 11 + termTag ∧ ρ 14 = 4 * ρ 12 + termTag ∧
      ρ 1 = Nat.pair (ρ 13) (ρ 14) := by
  simp only [congruenceRowFormula, numberFormula, number_binaryProofRowFormula,
    number_pairFormula, evalNumber]

/-- Addition commutativity has no proof children, but still checks the precise
conclusion syntax in addition to the proof payload. -/
def addCommRowFormula : NFormula :=
  .conj (pairFormula (.ref 6) (.ref 7) (.ref 10))
    (.conj (pairFormula (.ref 7) (.ref 6) (.ref 11))
      (.conj (.equal (.ref 0) (.plus (.times (.lit 8) (.ref 10)) (.lit 7)))
        (.conj (.equal (.ref 13) (.plus (.times (.lit 4) (.ref 10)) (.lit 2)))
          (.conj (.equal (.ref 14) (.plus (.times (.lit 4) (.ref 11)) (.lit 2)))
            (pairFormula (.ref 13) (.ref 14) (.ref 1))))))

theorem number_addCommRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ addCommRowFormula ↔
      ρ 10 = Nat.pair (ρ 6) (ρ 7) ∧ ρ 11 = Nat.pair (ρ 7) (ρ 6) ∧
      ρ 0 = 8 * ρ 10 + 7 ∧ ρ 13 = 4 * ρ 10 + 2 ∧
      ρ 14 = 4 * ρ 11 + 2 ∧ ρ 1 = Nat.pair (ρ 13) (ρ 14) := by
  simp only [addCommRowFormula, numberFormula, number_pairFormula, evalNumber]

/-- Exact closed-evaluation row for a literal. -/
def literalEvaluationRowFormula : NFormula :=
  .equal (.ref 0) (.times (.lit 4) (.ref 1))

theorem number_literalEvaluationRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ literalEvaluationRowFormula ↔ ρ 0 = encodeATerm (.lit (ρ 1)) := by
  rfl

/-- Closed evaluation for binary terms: registers 0/1 are term/result; 2/3
and 4/5 are child term/result; register 6 is the paired child syntax. The child
trace obligations remain explicit, rather than being replaced by this local row. -/
def binaryEvaluationRowFormula (multiply : Bool) : NFormula :=
  .conj (pairFormula (.ref 2) (.ref 4) (.ref 6))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 4) (.ref 6))
      (.lit (if multiply then 3 else 2))))
      (.equal (.ref 1) (if multiply then .times (.ref 3) (.ref 5)
        else .plus (.ref 3) (.ref 5))))

theorem number_binaryEvaluationRowFormula (ρ : ℕ → ℕ) (multiply : Bool) :
    numberFormula ρ (binaryEvaluationRowFormula multiply) ↔
      ρ 6 = Nat.pair (ρ 2) (ρ 4) ∧
      ρ 0 = 4 * ρ 6 + (if multiply then 3 else 2) ∧
      ρ 1 = (if multiply then ρ 3 * ρ 5 else ρ 3 + ρ 5) := by
  cases multiply <;>
    simp only [binaryEvaluationRowFormula, numberFormula, number_pairFormula, evalNumber,
      Bool.false_eq_true, if_false, if_true]

/-- Every raw proof code has a canonical parsed syntax in the current eight-tag
encoding. Acceptance still requires successful checking of that syntax. -/
theorem encodeAProof_surjective : Function.Surjective encodeAProof := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Nat.mod_add_div n 8
    have hm := Nat.mod_lt n (by decide : 0 < 8)
    by_cases h0 : n % 8 = 0
    · obtain ⟨a, ha⟩ := encodeATerm_surjective (n / 8)
      exact ⟨.refl a, by simp only [encodeAProof, ha]; omega⟩
    by_cases h1 : n % 8 = 1
    · obtain ⟨e, he⟩ := encodeEquation_surjective (n / 8)
      exact ⟨.closed e, by simp only [encodeAProof, he]; omega⟩
    have hdiv : n / 8 < n := by omega
    by_cases h2 : n % 8 = 2
    · obtain ⟨p, hp⟩ := ih _ hdiv
      exact ⟨.symm p, by simp only [encodeAProof, hp]; omega⟩
    have hl : (Nat.unpair (n / 8)).1 < n :=
      lt_of_le_of_lt (Nat.unpair_left_le _) hdiv
    have hr : (Nat.unpair (n / 8)).2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hdiv
    obtain ⟨p, hp⟩ := ih _ hl
    obtain ⟨q, hq⟩ := ih _ hr
    by_cases h3 : n % 8 = 3
    · refine ⟨.trans p q, ?_⟩
      rw [encodeAProof, hp, hq, Nat.pair_unpair]
      omega
    by_cases h4 : n % 8 = 4
    · refine ⟨.plus p q, ?_⟩
      rw [encodeAProof, hp, hq, Nat.pair_unpair]
      omega
    by_cases h5 : n % 8 = 5
    · refine ⟨.times p q, ?_⟩
      rw [encodeAProof, hp, hq, Nat.pair_unpair]
      omega
    by_cases h6 : n % 8 = 6
    · obtain ⟨a, ha⟩ := encodeATerm_surjective (Nat.unpair (Nat.unpair (n / 8)).2).1
      obtain ⟨r, hr'⟩ := ih _
        (lt_of_le_of_lt (Nat.unpair_right_le _) hr)
      refine ⟨.inst (Nat.unpair (n / 8)).1 a r, ?_⟩
      rw [encodeAProof, ha, hr', Nat.pair_unpair, Nat.pair_unpair]
      omega
    · obtain ⟨e, he⟩ := encodeEquation_surjective (n / 8)
      refine ⟨.addComm e.1 e.2, ?_⟩
      change 8 * encodeEquation e + 7 = n
      rw [he]
      omega

theorem encode_decodeAProof (n : ℕ) (p : AProof) (h : decodeAProof n = some p) :
    encodeAProof p = n := by
  obtain ⟨q, rfl⟩ := encodeAProof_surjective n
  rw [decode_encodeAProof, Option.some.injEq] at h
  exact congrArg encodeAProof h.symm

/-- Local arithmetic symmetry plus the actual checked child gives exactly the
current raw-code checker acceptance. Arbitrary raw codes need no extra premise. -/
theorem symmetryRow_checked (ρ : ℕ → ℕ)
    (hrow : numberFormula ρ symmetryRowFormula)
    (hchild : checkArithmeticProof (ρ 2) (ρ 3) = true) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨hproof, hchildEq, houtEq⟩ := (number_symmetryRowFormula ρ).1 hrow
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff _ _).1 hchild
  have hpc := encode_decodeAProof _ _ hp
  have hec := encode_decodeEquation _ _ he
  have hab : encodeATerm e.1 = ρ 6 ∧ encodeATerm e.2 = ρ 7 :=
    Nat.pair_eq_pair.mp (hec.trans hchildEq)
  have hpout : ρ 0 = encodeAProof (.symm p) := by simp only [encodeAProof, hpc]; exact hproof
  have heout : ρ 1 = encodeEquation (e.2, e.1) := by
    simpa only [encodeEquation, hab.1, hab.2] using houtEq
  rw [hpout, heout, checkArithmeticProof_encode]
  simp [inferAProof, hi]

/-- Transitivity's arithmetic row and both actually checked children suffice.
The shared middle CODE forces the same middle TERM by the existing injection. -/
theorem transitivityRow_checked (ρ : ℕ → ℕ)
    (hrow : numberFormula ρ transitivityRowFormula)
    (hleft : checkArithmeticProof (ρ 2) (ρ 3) = true)
    (hright : checkArithmeticProof (ρ 4) (ρ 5) = true) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨⟨hpair, hproof⟩, hleftEq, hrightEq, houtEq⟩ :=
    (number_transitivityRowFormula ρ).1 hrow
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff _ _).1 hleft
  obtain ⟨q, f, hq, hf, hj⟩ := (checkArithmeticProof_iff _ _).1 hright
  have hpc := encode_decodeAProof _ _ hp
  have hqc := encode_decodeAProof _ _ hq
  have hec := encode_decodeEquation _ _ he
  have hfc := encode_decodeEquation _ _ hf
  have hab : encodeATerm e.1 = ρ 6 ∧ encodeATerm e.2 = ρ 7 :=
    Nat.pair_eq_pair.mp (hec.trans hleftEq)
  have hbc : encodeATerm f.1 = ρ 7 ∧ encodeATerm f.2 = ρ 8 :=
    Nat.pair_eq_pair.mp (hfc.trans hrightEq)
  have hmiddle : e.2 = f.1 := encodeATerm_injective (hab.2.trans hbc.1.symm)
  have hpout : ρ 0 = encodeAProof (.trans p q) := by
    simpa only [encodeAProof, hpc, hqc, hpair] using hproof
  have heout : ρ 1 = encodeEquation (e.1, f.2) := by
    simpa only [encodeEquation, hab.1, hbc.2] using houtEq
  rw [hpout, heout, checkArithmeticProof_encode]
  simp [inferAProof, hi, hj, hmiddle]

/-- The child checks are not replaced by the graph formula. With those actual
checks, the concrete arithmetic congruence row gives actual checker acceptance. -/
theorem congruenceRow_checked (ρ : ℕ → ℕ) (multiply : Bool)
    (hrow : numberFormula ρ (congruenceRowFormula
      (if multiply then 3 else 2) (if multiply then 5 else 4)))
    (hleft : checkArithmeticProof (ρ 2) (ρ 3) = true)
    (hright : checkArithmeticProof (ρ 4) (ρ 5) = true) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨⟨hpair, hproof⟩, hleftEq, hrightEq, hleftPair, hrightPair,
    houtLeft, houtRight, houtEq⟩ := (number_congruenceRowFormula ρ _ _).1 hrow
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff _ _).1 hleft
  obtain ⟨q, f, hq, hf, hj⟩ := (checkArithmeticProof_iff _ _).1 hright
  have hpc := encode_decodeAProof _ _ hp
  have hqc := encode_decodeAProof _ _ hq
  have hec := encode_decodeEquation _ _ he
  have hfc := encode_decodeEquation _ _ hf
  have hab : encodeATerm e.1 = ρ 6 ∧ encodeATerm e.2 = ρ 7 :=
    Nat.pair_eq_pair.mp (hec.trans hleftEq)
  have hcd : encodeATerm f.1 = ρ 8 ∧ encodeATerm f.2 = ρ 9 :=
    Nat.pair_eq_pair.mp (hfc.trans hrightEq)
  cases multiply with
  | false =>
    have hpout : ρ 0 = encodeAProof (.plus p q) := by
      simpa only [Bool.false_eq_true, if_false, encodeAProof, hpc, hqc, hpair] using hproof
    have heout : ρ 1 = encodeEquation (.plus e.1 f.1, .plus e.2 f.2) := by
      simpa only [encodeEquation, encodeATerm, hab.1, hab.2, hcd.1, hcd.2,
        houtLeft, houtRight, Bool.false_eq_true, if_false, hleftPair, hrightPair] using houtEq
    rw [hpout, heout, checkArithmeticProof_encode]
    simp [inferAProof, hi, hj]
  | true =>
    have hpout : ρ 0 = encodeAProof (.times p q) := by
      simpa only [if_true, encodeAProof, hpc, hqc, hpair] using hproof
    have heout : ρ 1 = encodeEquation (.times e.1 f.1, .times e.2 f.2) := by
      simpa only [encodeEquation, encodeATerm, hab.1, hab.2, hcd.1, hcd.2,
        houtLeft, houtRight, if_true, hleftPair, hrightPair] using houtEq
    rw [hpout, heout, checkArithmeticProof_encode]
    simp [inferAProof, hi, hj]

theorem addCommRow_checked (ρ : ℕ → ℕ)
    (hrow : numberFormula ρ addCommRowFormula) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨hp, hr, hproof, hl, hb, he⟩ := (number_addCommRowFormula ρ).1 hrow
  obtain ⟨a, ha⟩ := encodeATerm_surjective (ρ 6)
  obtain ⟨b, hab⟩ := encodeATerm_surjective (ρ 7)
  have hpout : ρ 0 = encodeAProof (.addComm a b) := by
    simpa only [encodeAProof, encodeEquation, ha, hab, hp] using hproof
  have heout : ρ 1 = encodeEquation (.plus a b, .plus b a) := by
    simpa only [encodeEquation, encodeATerm, ha, hab, hl, hb, hp, hr] using he
  rw [hpout, heout, checkArithmeticProof_encode]
  rfl

/-- A closed-proof row requires equal results of two recursive calculation
traces. The formula records their code endpoints and result equality; calculation
trace acceptance is a separate, necessary child-row obligation. -/
def closedProofRowFormula : NFormula :=
  .conj (.equal (.ref 0) (.plus (.times (.lit 8) (.ref 1)) (.lit 1)))
    (.conj (pairFormula (.ref 6) (.ref 7) (.ref 1)) (.equal (.ref 8) (.ref 9)))

theorem number_closedProofRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ closedProofRowFormula ↔
      ρ 0 = 8 * ρ 1 + 1 ∧ ρ 1 = Nat.pair (ρ 6) (ρ 7) ∧ ρ 8 = ρ 9 := by
  simp only [closedProofRowFormula, numberFormula, number_pairFormula, evalNumber]

/-- Instantiation's arithmetic code shape, leaving two recursive term
substitution traces explicit. Registers 4/5 hold index/replacement term code;
6/7 and 8/9 hold the input and output term codes. There is NO substitution atom. -/
def instantiationRowFormula : NFormula :=
  .conj (pairFormula (.ref 5) (.ref 2) (.ref 10))
    (.conj (pairFormula (.ref 4) (.ref 10) (.ref 11))
      (.conj (.equal (.ref 0) (.plus (.times (.lit 8) (.ref 11)) (.lit 6)))
        (.conj (pairFormula (.ref 6) (.ref 7) (.ref 3))
          (pairFormula (.ref 8) (.ref 9) (.ref 1)))))

theorem number_instantiationRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ instantiationRowFormula ↔
      ρ 10 = Nat.pair (ρ 5) (ρ 2) ∧ ρ 11 = Nat.pair (ρ 4) (ρ 10) ∧
      ρ 0 = 8 * ρ 11 + 6 ∧ ρ 3 = Nat.pair (ρ 6) (ρ 7) ∧
      ρ 1 = Nat.pair (ρ 8) (ρ 9) := by
  simp only [instantiationRowFormula, numberFormula, number_pairFormula, evalNumber]

theorem literalEvaluationRow_trace (ρ : ℕ → ℕ)
    (hrow : numberFormula ρ literalEvaluationRowFormula) :
    ∃ a, decodeATerm (ρ 0) = some a ∧ ClosedValueTrace a (ρ 1) := by
  rw [(number_literalEvaluationRowFormula ρ).1 hrow]
  exact ⟨.lit (ρ 1), decode_encodeATerm _, .lit (ρ 1)⟩

/-- The arithmetic binary calculation row composes the actual finite child
calculations. This is not an evaluation oracle or an assumed semantic fact. -/
theorem binaryEvaluationRow_trace (ρ : ℕ → ℕ) (multiply : Bool)
    (hrow : numberFormula ρ (binaryEvaluationRowFormula multiply))
    (hleft : ∃ a, decodeATerm (ρ 2) = some a ∧ ClosedValueTrace a (ρ 3))
    (hright : ∃ b, decodeATerm (ρ 4) = some b ∧ ClosedValueTrace b (ρ 5)) :
    ∃ c, decodeATerm (ρ 0) = some c ∧ ClosedValueTrace c (ρ 1) := by
  obtain ⟨hp, hcode, hv⟩ := (number_binaryEvaluationRowFormula ρ multiply).1 hrow
  obtain ⟨a, ha, hta⟩ := hleft
  obtain ⟨b, hb, htb⟩ := hright
  have hac := encode_decodeATerm _ _ ha
  have hbc := encode_decodeATerm _ _ hb
  cases multiply with
  | false =>
    have hcode' : ρ 0 = encodeATerm (.plus a b) := by
      simpa only [encodeATerm, hac, hbc, hp, Bool.false_eq_true, if_false] using hcode
    have hv' : ρ 1 = ρ 3 + ρ 5 := by simpa using hv
    rw [hcode', hv']
    exact ⟨.plus a b, decode_encodeATerm _, .plus hta htb⟩
  | true =>
    have hcode' : ρ 0 = encodeATerm (.times a b) := by
      simpa only [encodeATerm, hac, hbc, hp, if_true] using hcode
    have hv' : ρ 1 = ρ 3 * ρ 5 := by simpa using hv
    rw [hcode', hv']
    exact ⟨.times a b, decode_encodeATerm _, .times hta htb⟩

theorem closedProofRow_checked (ρ : ℕ → ℕ)
    (hrow : numberFormula ρ closedProofRowFormula)
    (hleft : ∃ a, decodeATerm (ρ 6) = some a ∧ ClosedValueTrace a (ρ 8))
    (hright : ∃ b, decodeATerm (ρ 7) = some b ∧ ClosedValueTrace b (ρ 9)) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨hp, he, hv⟩ := (number_closedProofRowFormula ρ).1 hrow
  obtain ⟨a, ha, hta⟩ := hleft
  obtain ⟨b, hb, htb⟩ := hright
  have hac := encode_decodeATerm _ _ ha
  have hbc := encode_decodeATerm _ _ hb
  have heout : ρ 1 = encodeEquation (a, b) := by
    simpa only [encodeEquation, hac, hbc] using he
  have hpout : ρ 0 = encodeAProof (.closed (a, b)) := by
    simpa only [encodeAProof, heout] using hp
  rw [hpout, heout, checkArithmeticProof_encode]
  apply proofInferenceTrace_sound
  exact .closed hta (hv ▸ htb)

/-- Arithmetic code shape plus the actual recursive substitution results and
checked child gives the current instantiation rule. The substitution results
are explicit obligations; they have not been made primitive formula atoms. -/
theorem instantiationRow_checked (ρ : ℕ → ℕ) (a l r : ATerm)
    (hrow : numberFormula ρ instantiationRowFormula)
    (hreplacement : encodeATerm a = ρ 5)
    (hleft : encodeATerm l = ρ 6) (hright : encodeATerm r = ρ 7)
    (hleftSub : encodeATerm (substituteA (ρ 4) a l) = ρ 8)
    (hrightSub : encodeATerm (substituteA (ρ 4) a r) = ρ 9)
    (hchild : checkArithmeticProof (ρ 2) (ρ 3) = true) :
    checkArithmeticProof (ρ 0) (ρ 1) = true := by
  obtain ⟨hpair, houter, hproof, hchildEq, houtEq⟩ :=
    (number_instantiationRowFormula ρ).1 hrow
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff _ _).1 hchild
  have hpc := encode_decodeAProof _ _ hp
  have hec := encode_decodeEquation _ _ he
  have helr : e = (l, r) := by
    apply encodeEquation_injective
    simpa only [encodeEquation, hleft, hright] using hec.trans hchildEq
  subst e
  have hpout : ρ 0 = encodeAProof (.inst (ρ 4) a p) := by
    simpa only [encodeAProof, hreplacement, hpc, hpair, houter] using hproof
  have heout : ρ 1 = encodeEquation (substituteEquation (ρ 4) a (l, r)) := by
    simpa only [encodeEquation, substituteEquation, hleftSub, hrightSub] using houtEq
  rw [hpout, heout, checkArithmeticProof_encode]
  simp [inferAProof, hi]

/-- The raw checker is exactly existence of a finite trace with these precise
input/output codes. This is the bridge for a uniform finite-table construction;
the quantified syntactic objects here are NOT claimed to be an NFormula. -/
theorem checkArithmeticProof_iff_encodedTrace (pCode eCode : ℕ) :
    checkArithmeticProof pCode eCode = true ↔
      ∃ p e, encodeAProof p = pCode ∧ encodeEquation e = eCode ∧
        ProofInferenceTrace p e := by
  constructor
  · intro h
    obtain ⟨p, e, hp, he, ht⟩ := (checkArithmeticProof_iff_trace _ _).1 h
    exact ⟨p, e, encode_decodeAProof _ _ hp, encode_decodeEquation _ _ he, ht⟩
  · rintro ⟨p, e, rfl, rfl, ht⟩
    exact (checkArithmeticProof_encode p e).2 (proofInferenceTrace_sound ht)

/-- The native interpretation of the exact transitivity graph composes the two
actually checked children, with the existing full-state arithmetic witness. -/
-- Review role: MAIN | Logicality.NativeArithmetic.native_transitivityRow_reproduction
theorem native_transitivityRow_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (hrow : NativeFormula (prepareRegisters s ρ) transitivityRowFormula)
    (hleft : checkArithmeticProof (ρ 2) (ρ 3) = true)
    (hright : checkArithmeticProof (ρ 4) (ρ 5) = true) :
    ∃ p e, decodeAProof (ρ 0) = some p ∧ decodeEquation (ρ 1) = some e ∧
      (arithmeticDatum compact).Event (arithmeticPacket s e p)
        (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 :=
  checkedCode_reproductiveWitness s hs (ρ 0) (ρ 1)
    (transitivityRow_checked ρ ((nativeFormula_prepare s ρ _).1 hrow) hleft hright)

end Drk.Logicality.NativeArithmetic
