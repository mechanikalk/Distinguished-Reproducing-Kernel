import NativeGeometryCore

/-! Finite numeral codes for complete native scalar terms, formulas and
normalization certificates. Raw checking decodes both syntax trees and runs the
native checker; no theorem-name opcode or arithmetic acceptance proxy is used.
The alphabet is packed in base16. Register indices use a terminating unary
prefix, preserving arbitrary indices without a bounded-register assumption. -/
set_option genInjectivity false
namespace Concise.NativeGeometryCodecs
open NativeGeometryCore

def pack : List Nat → Nat
  | [] => 0
  | d :: ds => d + 1 + 16 * pack ds

def unpackFuel : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel + 1, n =>
    if n = 0 then some []
    else if n % 16 = 0 then none
    else do
      let ds ← unpackFuel fuel (n / 16)
      return (n % 16 - 1) :: ds

def unpack (n : Nat) : Option (List Nat) := unpackFuel (n + 1) n

theorem length_le_pack (ds : List Nat) : ds.length ≤ pack ds := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d ds ih => simp only [List.length_cons, pack]; omega

theorem unpackFuel_pack (ds : List Nat) (h : ∀ d ∈ ds, d < 15)
    (fuel : Nat) (hf : ds.length < fuel) : unpackFuel fuel (pack ds) = some ds := by
  induction ds generalizing fuel with
  | nil => cases fuel <;> simp_all [unpackFuel, pack]
  | cons d ds ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hd : d < 15 := h d (by simp)
      have hds : ∀ e ∈ ds, e < 15 := fun e he => h e (by simp [he])
      have hpos : d + 1 + 16 * pack ds ≠ 0 := by omega
      have hmod : (d + 1 + 16 * pack ds) % 16 = d + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (d + 1 + 16 * pack ds) / 16 = pack ds := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      simp only [pack, unpackFuel, hpos, if_false, hmod, hdiv]
      have hn : d + 1 ≠ 0 := by omega
      rw [if_neg hn, ih hds fuel (by simpa using hf)]
      simp

theorem unpack_pack (ds : List Nat) (h : ∀ d ∈ ds, d < 15) :
    unpack (pack ds) = some ds :=
  unpackFuel_pack ds h _ (Nat.lt_succ_of_le (length_le_pack ds))

def indexTokens : Nat → List Nat
  | 0 => [1]
  | n + 1 => 0 :: indexTokens n

def parseIndex : List Nat → Option (Nat × List Nat)
  | [] => none
  | 1 :: rest => some (0, rest)
  | 0 :: rest => do
    let (n, rest) ← parseIndex rest
    return (n + 1, rest)
  | _ => none

theorem parseIndex_tokens (n : Nat) (rest : List Nat) :
    parseIndex (indexTokens n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indexTokens, parseIndex, ih]

theorem indexTokens_bounded (n : Nat) : ∀ d ∈ indexTokens n, d < 15 := by
  induction n with
  | zero => simp [indexTokens]
  | succ n ih => simpa [indexTokens] using ih

def termTokens : Term → List Nat
  | .var i => 0 :: indexTokens i
  | .zero => [1]
  | .one => [2]
  | .neg a => 3 :: termTokens a
  | .add a b => 4 :: (termTokens a ++ termTokens b)
  | .mul a b => 5 :: (termTokens a ++ termTokens b)
  | .inv a => 6 :: termTokens a
  | .conj a => 7 :: termTokens a

def parseTerm : Nat → List Nat → Option (Term × List Nat)
  | 0, _ => none
  | fuel + 1, ts =>
    match ts with
    | 0 :: rest => do
      let (i, rest) ← parseIndex rest
      return (.var i, rest)
    | 1 :: rest => some (.zero, rest)
    | 2 :: rest => some (.one, rest)
    | 3 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      return (.neg a, rest)
    | 4 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      let (b, rest) ← parseTerm fuel rest
      return (.add a b, rest)
    | 5 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      let (b, rest) ← parseTerm fuel rest
      return (.mul a b, rest)
    | 6 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      return (.inv a, rest)
    | 7 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      return (.conj a, rest)
    | _ => none

theorem termTokens_bounded (t : Term) : ∀ d ∈ termTokens t, d < 15 := by
  induction t <;> simp_all [termTokens, or_imp]
  exact indexTokens_bounded _

theorem termTokens_pos (t : Term) : 0 < (termTokens t).length := by
  cases t <;> simp [termTokens]

theorem parseTerm_tokens (t : Term) (fuel : Nat) (rest : List Nat)
    (hf : (termTokens t).length ≤ fuel) :
    parseTerm fuel (termTokens t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | var i =>
    cases fuel with
    | zero => have := termTokens_pos (.var i); omega
    | succ fuel => simp [termTokens, parseTerm, parseIndex_tokens]
  | zero => cases fuel <;> simp_all [termTokens, parseTerm]
  | one => cases fuel <;> simp_all [termTokens, parseTerm]
  | neg a ih =>
    cases fuel with
    | zero => have := termTokens_pos (.neg a); omega
    | succ fuel =>
      simp only [termTokens, List.length_cons, Nat.succ_le_succ_iff] at hf
      simp [termTokens, parseTerm, ih fuel rest hf]
  | inv a ih =>
    cases fuel with
    | zero => have := termTokens_pos (.inv a); omega
    | succ fuel =>
      simp only [termTokens, List.length_cons, Nat.succ_le_succ_iff] at hf
      simp [termTokens, parseTerm, ih fuel rest hf]
  | conj a ih =>
    cases fuel with
    | zero => have := termTokens_pos (.conj a); omega
    | succ fuel =>
      simp only [termTokens, List.length_cons, Nat.succ_le_succ_iff] at hf
      simp [termTokens, parseTerm, ih fuel rest hf]
  | add a b ia ib =>
    cases fuel with
    | zero => have := termTokens_pos (.add a b); omega
    | succ fuel =>
      simp only [termTokens, List.length_cons, List.length_append] at hf
      simp [termTokens, parseTerm, List.append_assoc, ia fuel (termTokens b ++ rest) (by omega), ib fuel rest (by omega)]
  | mul a b ia ib =>
    cases fuel with
    | zero => have := termTokens_pos (.mul a b); omega
    | succ fuel =>
      simp only [termTokens, List.length_cons, List.length_append] at hf
      simp [termTokens, parseTerm, List.append_assoc, ia fuel (termTokens b ++ rest) (by omega), ib fuel rest (by omega)]

def formulaTokens : Formula → List Nat
  | .eq a b => 0 :: (termTokens a ++ termTokens b)
  | .nonzero a => 1 :: termTokens a
  | .conj a b => 2 :: (formulaTokens a ++ formulaTokens b)
  | .imp a b => 3 :: (formulaTokens a ++ formulaTokens b)
  | .all i body => 4 :: (indexTokens i ++ formulaTokens body)

def parseFormula : Nat → List Nat → Option (Formula × List Nat)
  | 0, _ => none
  | fuel + 1, ts =>
    match ts with
    | 0 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      let (b, rest) ← parseTerm fuel rest
      return (.eq a b, rest)
    | 1 :: rest => do
      let (a, rest) ← parseTerm fuel rest
      return (.nonzero a, rest)
    | 2 :: rest => do
      let (a, rest) ← parseFormula fuel rest
      let (b, rest) ← parseFormula fuel rest
      return (.conj a b, rest)
    | 3 :: rest => do
      let (a, rest) ← parseFormula fuel rest
      let (b, rest) ← parseFormula fuel rest
      return (.imp a b, rest)
    | 4 :: rest => do
      let (i, rest) ← parseIndex rest
      let (body, rest) ← parseFormula fuel rest
      return (.all i body, rest)
    | _ => none

theorem formulaTokens_bounded (f : Formula) : ∀ d ∈ formulaTokens f, d < 15 := by
  induction f <;> simp_all [formulaTokens, or_imp, forall_and]
  · exact ⟨termTokens_bounded _, termTokens_bounded _⟩
  · exact termTokens_bounded _
  · exact indexTokens_bounded _

theorem formulaTokens_pos (f : Formula) : 0 < (formulaTokens f).length := by
  cases f <;> simp [formulaTokens]

theorem parseFormula_tokens (f : Formula) (fuel : Nat) (rest : List Nat)
    (hf : (formulaTokens f).length ≤ fuel) :
    parseFormula fuel (formulaTokens f ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | eq a b =>
    cases fuel with
    | zero => have := formulaTokens_pos (.eq a b); omega
    | succ fuel =>
      simp only [formulaTokens, List.length_cons, List.length_append] at hf
      simp [formulaTokens, parseFormula, List.append_assoc,
        parseTerm_tokens a fuel (termTokens b ++ rest) (by omega), parseTerm_tokens b fuel rest (by omega)]
  | nonzero a =>
    cases fuel with
    | zero => have := formulaTokens_pos (.nonzero a); omega
    | succ fuel =>
      simp only [formulaTokens, List.length_cons, Nat.succ_le_succ_iff] at hf
      simp [formulaTokens, parseFormula, parseTerm_tokens a fuel rest hf]
  | conj a b ia ib =>
    cases fuel with
    | zero => have := formulaTokens_pos (.conj a b); omega
    | succ fuel =>
      simp only [formulaTokens, List.length_cons, List.length_append] at hf
      simp [formulaTokens, parseFormula, List.append_assoc, ia fuel (formulaTokens b ++ rest) (by omega), ib fuel rest (by omega)]
  | imp a b ia ib =>
    cases fuel with
    | zero => have := formulaTokens_pos (.imp a b); omega
    | succ fuel =>
      simp only [formulaTokens, List.length_cons, List.length_append] at hf
      simp [formulaTokens, parseFormula, List.append_assoc, ia fuel (formulaTokens b ++ rest) (by omega), ib fuel rest (by omega)]
  | all i body ih =>
    cases fuel with
    | zero => have := formulaTokens_pos (.all i body); omega
    | succ fuel =>
      simp only [formulaTokens, List.length_cons, List.length_append] at hf
      simp [formulaTokens, parseFormula, List.append_assoc, parseIndex_tokens,
        ih fuel rest (by omega)]

def finish {α : Type} : Option (α × List Nat) → Option α
  | some (a, []) => some a
  | _ => none

def encodeTerm (t : Term) : Nat := pack (termTokens t)
def encodeFormula (f : Formula) : Nat := pack (formulaTokens f)
def proofTokens : Proof → List Nat
  | .normalize f => 0 :: formulaTokens f

def encodeProof (p : Proof) : Nat := pack (proofTokens p)

def decodeTerm (n : Nat) : Option Term := do
  let ts ← unpack n
  finish (parseTerm ts.length ts)

def decodeFormula (n : Nat) : Option Formula := do
  let ts ← unpack n
  finish (parseFormula ts.length ts)

def decodeProof (n : Nat) : Option Proof := do
  let ts ← unpack n
  match ts with
  | 0 :: rest => do
    let f ← finish (parseFormula rest.length rest)
    return .normalize f
  | _ => none

theorem decodeTerm_encode (t : Term) : decodeTerm (encodeTerm t) = some t := by
  simp only [decodeTerm, encodeTerm, unpack_pack _ (termTokens_bounded t)]
  have h := parseTerm_tokens t (termTokens t).length [] (Nat.le_refl _)
  simpa [finish] using congrArg finish h

theorem decodeFormula_encode (f : Formula) : decodeFormula (encodeFormula f) = some f := by
  simp only [decodeFormula, encodeFormula, unpack_pack _ (formulaTokens_bounded f)]
  have h := parseFormula_tokens f (formulaTokens f).length [] (Nat.le_refl _)
  simpa [finish] using congrArg finish h

theorem decodeProof_encode (p : Proof) : decodeProof (encodeProof p) = some p := by
  cases p with
  | normalize f =>
    have hb : ∀ d ∈ 0 :: formulaTokens f, d < 15 := by simpa using formulaTokens_bounded f
    simp only [decodeProof, encodeProof, proofTokens, unpack_pack _ hb]
    have h := parseFormula_tokens f (formulaTokens f).length [] (Nat.le_refl _)
    simp only [List.append_nil] at h
    simp [h, finish]

theorem encodeTerm_injective {a b : Term} (h : encodeTerm a = encodeTerm b) : a = b := by
  have h' := congrArg decodeTerm h
  rw [decodeTerm_encode, decodeTerm_encode] at h'
  exact Option.some.inj h'

theorem encodeFormula_injective {a b : Formula} (h : encodeFormula a = encodeFormula b) : a = b := by
  have h' := congrArg decodeFormula h
  rw [decodeFormula_encode, decodeFormula_encode] at h'
  exact Option.some.inj h'

theorem encodeProof_injective {a b : Proof} (h : encodeProof a = encodeProof b) : a = b := by
  have h' := congrArg decodeProof h
  rw [decodeProof_encode, decodeProof_encode] at h'
  exact Option.some.inj h'

/-- Both exact raw syntax codes are decoded before native checking. -/
def checkCode (proofCode formulaCode : Nat) : Bool :=
  match decodeProof proofCode, decodeFormula formulaCode with
  | some p, some f => NativeGeometryCore.check p f
  | _, _ => false

theorem checkCode_encoded (p : Proof) (f : Formula) :
    checkCode (encodeProof p) (encodeFormula f) = NativeGeometryCore.check p f := by
  simp [checkCode, decodeProof_encode, decodeFormula_encode]

theorem checkCode_decoded {q n : Nat} (h : checkCode q n = true) :
    ∃ p f, decodeProof q = some p ∧ decodeFormula n = some f ∧
      NativeGeometryCore.check p f = true := by
  cases hp : decodeProof q with
  | none => simp [checkCode, hp] at h
  | some p =>
    cases hf : decodeFormula n with
    | none => simp [checkCode, hf] at h
    | some f => exact ⟨p, f, rfl, rfl, by simpa [checkCode, hp, hf] using h⟩

theorem checkCode_formula {q : Nat} {f : Formula}
    (h : checkCode q (encodeFormula f) = true) :
    ∃ p, decodeProof q = some p ∧ NativeGeometryCore.check p f = true := by
  obtain ⟨p, g, hp, hg, hc⟩ := checkCode_decoded h
  rw [decodeFormula_encode] at hg
  cases Option.some.inj hg
  exact ⟨p, hp, hc⟩

end Concise.NativeGeometryCodecs
