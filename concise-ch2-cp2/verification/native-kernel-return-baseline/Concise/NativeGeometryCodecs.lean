import Concise.NativeGeometryCore

/-! Finite numeral codes for complete native scalar terms, formulas and
normalization certificates. Raw checking decodes both syntax trees and runs the
native checker; no theorem-name opcode or arithmetic acceptance proxy is used.
The alphabet is packed in base16. Register indices use a terminating unary
prefix, preserving arbitrary indices without a bounded-register assumption. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeGeometryCodecs
open NativeGeometryCore

theorem sub_added_right (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact ih

theorem div_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.div.go y hy fuel₁ x h₁ = Nat.div.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.div.go y hy fuel₁ (x-y) _ + 1 else 0) =
        (if h : y ≤ x then Nat.div.go y hy fuel₂ (x-y) _ + 1 else 0)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact congrArg Nat.succ (ih _ _ _ _)
      · rw [dif_neg h, dif_neg h]

theorem div_unroll (x y : Nat) (hy : 0 < y) :
    x / y = if y ≤ x then (x-y)/y+1 else 0 := by
  change Nat.div x y = _
  delta Nat.div
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.div.go y hy x (x-y) _ + 1 else 0) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h]
    change _ = Nat.div (x-y) y + 1
    delta Nat.div
    rw [dif_pos hy]
    exact congrArg Nat.succ (div_go_congr y hy _ _ _ _ _)
  · rw [dif_neg h, if_neg h]

theorem div_small (x y : Nat) (h : x < y) : x / y = 0 := by
  rw [div_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem mod_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.modCore.go y hy fuel₁ x h₁ = Nat.modCore.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.modCore.go y hy fuel₁ (x-y) _ else x) =
        (if h : y ≤ x then Nat.modCore.go y hy fuel₂ (x-y) _ else x)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact ih _ _ _ _
      · rw [dif_neg h, dif_neg h]

theorem modcore_unroll (x y : Nat) (hy : 0 < y) :
    Nat.modCore x y = if y ≤ x then Nat.modCore (x-y) y else x := by
  delta Nat.modCore
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.modCore.go y hy x (x-y) _ else x) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h, dif_pos hy]
    exact mod_go_congr y hy _ _ _ _ _
  · rw [dif_neg h, if_neg h]

theorem modcore_small (x y : Nat) (h : x < y) : Nat.modCore x y = x := by
  rw [modcore_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem modcore_eq_mod (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  cases x with
  | zero => exact modcore_small 0 y hy
  | succ x =>
    change Nat.modCore (x+1) y = if y ≤ x+1 then Nat.modCore (x+1) y else x+1
    by_cases h : y ≤ x+1
    · rw [if_pos h]
    · rw [if_neg h]
      exact modcore_small _ _ (Nat.lt_of_not_ge h)

theorem mod_unroll (x y : Nat) (hy : 0 < y) :
    x % y = if y ≤ x then (x-y)%y else x := by
  rw [← modcore_eq_mod x y hy, modcore_unroll x y hy]
  by_cases h : y ≤ x
  · rw [if_pos h, if_pos h]
    exact modcore_eq_mod _ _ hy
  · rw [if_neg h, if_neg h]

theorem mod_small (x y : Nat) (h : x < y) : x % y = x := by
  rw [mod_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem tagged_div (k n r : Nat) (hk : 0 < k) (hr : r < k) : (k*n+r)/k=n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact div_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, div_unroll _ k hk, if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]

theorem tagged_mod (k n r : Nat) (hr : r < k) : (k*n+r)%k=r := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact mod_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, mod_unroll _ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hr),
      if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]


def DigitsBounded : List Nat → Prop
  | [] => True
  | d :: ds => d < 15 ∧ DigitsBounded ds

theorem append_nil (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem append_assoc (xs ys zs : List α) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem length_append (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.succ_add]

theorem bounded_append (xs ys : List Nat) (hx : DigitsBounded xs) (hy : DigitsBounded ys) :
    DigitsBounded (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => exact ⟨hx.1, ih hx.2⟩

theorem left_bound {a b fuel : Nat} (h : a + b + 1 ≤ fuel + 1) : a ≤ fuel :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_succ_le_succ h)

theorem right_bound {a b fuel : Nat} (h : a + b + 1 ≤ fuel + 1) : b ≤ fuel :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_of_succ_le_succ h)

theorem positive_not_le_zero {a : Nat} (hp : 0 < a) (h : a ≤ 0) : False :=
  Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hp h)

def pack : List Nat → Nat
  | [] => 0
  | d :: ds => 16 * pack ds + (d + 1)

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
  | cons d ds ih =>
    exact Nat.succ_le_succ (Nat.le_trans ih
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
        (Nat.le_add_right _ d)))

theorem unpackFuel_pack (ds : List Nat) (h : DigitsBounded ds)
    (fuel : Nat) (hf : ds.length < fuel) : unpackFuel fuel (pack ds) = some ds := by
  induction ds generalizing fuel with
  | nil =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ fuel => rfl
  | cons d ds ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ fuel =>
      have hd : d + 1 < 16 := Nat.succ_lt_succ h.1
      have hpos : 16 * pack ds + (d + 1) ≠ 0 := by intro hz; cases hz
      have hmod := tagged_mod 16 (pack ds) (d + 1) hd
      have hdiv := tagged_div 16 (pack ds) (d + 1) (by decide) hd
      have hn : d + 1 ≠ 0 := by intro hz; cases hz
      rw [pack, unpackFuel, if_neg hpos, hmod, if_neg hn, hdiv,
        ih h.2 fuel (Nat.le_of_succ_le_succ hf)]
      rfl

theorem unpack_pack (ds : List Nat) (h : DigitsBounded ds) :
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
  | succ n ih =>
    change (parseIndex (indexTokens n ++ rest) >>= fun v => some (v.1 + 1, v.2)) = _
    rw [ih]
    rfl

theorem indexTokens_bounded (n : Nat) : DigitsBounded (indexTokens n) := by
  induction n with
  | zero => exact ⟨by decide, True.intro⟩
  | succ n ih => exact ⟨by decide, ih⟩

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

theorem termTokens_bounded (t : Term) : DigitsBounded (termTokens t) := by
  induction t with
  | var i => exact ⟨by decide, indexTokens_bounded i⟩
  | zero => exact ⟨by decide, True.intro⟩
  | one => exact ⟨by decide, True.intro⟩
  | neg a ih => exact ⟨by decide, ih⟩
  | add a b ia ib => exact ⟨by decide, bounded_append _ _ ia ib⟩
  | mul a b ia ib => exact ⟨by decide, bounded_append _ _ ia ib⟩
  | inv a ih => exact ⟨by decide, ih⟩
  | conj a ih => exact ⟨by decide, ih⟩

theorem termTokens_pos (t : Term) : 0 < (termTokens t).length := by
  cases t <;> exact Nat.zero_lt_succ _

theorem parseTerm_tokens (t : Term) (fuel : Nat) (rest : List Nat)
    (hf : (termTokens t).length ≤ fuel) :
    parseTerm fuel (termTokens t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | var i =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.var i)) hf)
    | succ fuel =>
      change (parseIndex (indexTokens i ++ rest) >>= fun v => some (Term.var v.1, v.2)) = _
      rw [parseIndex_tokens]
      rfl
  | zero =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos .zero) hf)
    | succ fuel => rfl
  | one =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos .one) hf)
    | succ fuel => rfl
  | neg a ih =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.neg a)) hf)
    | succ fuel =>
      change (termTokens a).length + 1 ≤ fuel + 1 at hf
      change (parseTerm fuel (termTokens a ++ rest) >>= fun v => some (Term.neg v.1, v.2)) = _
      rw [ih fuel rest (Nat.le_of_succ_le_succ hf)]
      rfl
  | inv a ih =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.inv a)) hf)
    | succ fuel =>
      change (termTokens a).length + 1 ≤ fuel + 1 at hf
      change (parseTerm fuel (termTokens a ++ rest) >>= fun v => some (Term.inv v.1, v.2)) = _
      rw [ih fuel rest (Nat.le_of_succ_le_succ hf)]
      rfl
  | conj a ih =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.conj a)) hf)
    | succ fuel =>
      change (termTokens a).length + 1 ≤ fuel + 1 at hf
      change (parseTerm fuel (termTokens a ++ rest) >>= fun v => some (Term.conj v.1, v.2)) = _
      rw [ih fuel rest (Nat.le_of_succ_le_succ hf)]
      rfl
  | add a b ia ib =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.add a b)) hf)
    | succ fuel =>
      change (termTokens a ++ termTokens b).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseTerm fuel ((termTokens a ++ termTokens b) ++ rest) >>= fun va =>
        parseTerm fuel va.2 >>= fun vb => some (Term.add va.1 vb.1, vb.2)) = _
      rw [append_assoc, ia fuel (termTokens b ++ rest) (left_bound hf)]
      change (parseTerm fuel (termTokens b ++ rest) >>= fun vb => some (Term.add a vb.1, vb.2)) = _
      rw [ib fuel rest (right_bound hf)]
      rfl
  | mul a b ia ib =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (termTokens_pos (.mul a b)) hf)
    | succ fuel =>
      change (termTokens a ++ termTokens b).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseTerm fuel ((termTokens a ++ termTokens b) ++ rest) >>= fun va =>
        parseTerm fuel va.2 >>= fun vb => some (Term.mul va.1 vb.1, vb.2)) = _
      rw [append_assoc, ia fuel (termTokens b ++ rest) (left_bound hf)]
      change (parseTerm fuel (termTokens b ++ rest) >>= fun vb => some (Term.mul a vb.1, vb.2)) = _
      rw [ib fuel rest (right_bound hf)]
      rfl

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

theorem formulaTokens_bounded (f : Formula) : DigitsBounded (formulaTokens f) := by
  induction f with
  | eq a b => exact ⟨by decide, bounded_append _ _ (termTokens_bounded a) (termTokens_bounded b)⟩
  | nonzero a => exact ⟨by decide, termTokens_bounded a⟩
  | conj a b ia ib => exact ⟨by decide, bounded_append _ _ ia ib⟩
  | imp a b ia ib => exact ⟨by decide, bounded_append _ _ ia ib⟩
  | all i body ih => exact ⟨by decide, bounded_append _ _ (indexTokens_bounded i) ih⟩

theorem formulaTokens_pos (f : Formula) : 0 < (formulaTokens f).length := by
  cases f <;> exact Nat.zero_lt_succ _

theorem parseFormula_tokens (f : Formula) (fuel : Nat) (rest : List Nat)
    (hf : (formulaTokens f).length ≤ fuel) :
    parseFormula fuel (formulaTokens f ++ rest) = some (f, rest) := by
  induction f generalizing fuel rest with
  | eq a b =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (formulaTokens_pos (.eq a b)) hf)
    | succ fuel =>
      change (termTokens a ++ termTokens b).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseTerm fuel ((termTokens a ++ termTokens b) ++ rest) >>= fun va =>
        parseTerm fuel va.2 >>= fun vb => some (Formula.eq va.1 vb.1, vb.2)) = _
      rw [append_assoc, parseTerm_tokens a fuel (termTokens b ++ rest) (left_bound hf)]
      change (parseTerm fuel (termTokens b ++ rest) >>= fun vb => some (Formula.eq a vb.1, vb.2)) = _
      rw [parseTerm_tokens b fuel rest (right_bound hf)]
      rfl
  | nonzero a =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (formulaTokens_pos (.nonzero a)) hf)
    | succ fuel =>
      change (termTokens a).length + 1 ≤ fuel + 1 at hf
      change (parseTerm fuel (termTokens a ++ rest) >>= fun v => some (Formula.nonzero v.1, v.2)) = _
      rw [parseTerm_tokens a fuel rest (Nat.le_of_succ_le_succ hf)]
      rfl
  | conj a b ia ib =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (formulaTokens_pos (.conj a b)) hf)
    | succ fuel =>
      change (formulaTokens a ++ formulaTokens b).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseFormula fuel ((formulaTokens a ++ formulaTokens b) ++ rest) >>= fun va =>
        parseFormula fuel va.2 >>= fun vb => some (Formula.conj va.1 vb.1, vb.2)) = _
      rw [append_assoc, ia fuel (formulaTokens b ++ rest) (left_bound hf)]
      change (parseFormula fuel (formulaTokens b ++ rest) >>= fun vb => some (Formula.conj a vb.1, vb.2)) = _
      rw [ib fuel rest (right_bound hf)]
      rfl
  | imp a b ia ib =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (formulaTokens_pos (.imp a b)) hf)
    | succ fuel =>
      change (formulaTokens a ++ formulaTokens b).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseFormula fuel ((formulaTokens a ++ formulaTokens b) ++ rest) >>= fun va =>
        parseFormula fuel va.2 >>= fun vb => some (Formula.imp va.1 vb.1, vb.2)) = _
      rw [append_assoc, ia fuel (formulaTokens b ++ rest) (left_bound hf)]
      change (parseFormula fuel (formulaTokens b ++ rest) >>= fun vb => some (Formula.imp a vb.1, vb.2)) = _
      rw [ib fuel rest (right_bound hf)]
      rfl
  | all i body ih =>
    cases fuel with
    | zero => exact False.elim (positive_not_le_zero (formulaTokens_pos (.all i body)) hf)
    | succ fuel =>
      change (indexTokens i ++ formulaTokens body).length + 1 ≤ fuel + 1 at hf
      rw [length_append] at hf
      change (parseIndex ((indexTokens i ++ formulaTokens body) ++ rest) >>= fun vi =>
        parseFormula fuel vi.2 >>= fun vb => some (Formula.all vi.1 vb.1, vb.2)) = _
      rw [append_assoc, parseIndex_tokens]
      change (parseFormula fuel (formulaTokens body ++ rest) >>= fun vb => some (Formula.all i vb.1, vb.2)) = _
      rw [ih fuel rest (right_bound hf)]
      rfl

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
  simpa only [append_nil, finish] using congrArg finish h

theorem decodeFormula_encode (f : Formula) : decodeFormula (encodeFormula f) = some f := by
  simp only [decodeFormula, encodeFormula, unpack_pack _ (formulaTokens_bounded f)]
  have h := parseFormula_tokens f (formulaTokens f).length [] (Nat.le_refl _)
  simpa only [append_nil, finish] using congrArg finish h

theorem decodeProof_encode (p : Proof) : decodeProof (encodeProof p) = some p := by
  cases p with
  | normalize f =>
    have hb : DigitsBounded (0 :: formulaTokens f) := ⟨by decide, formulaTokens_bounded f⟩
    unfold encodeProof proofTokens decodeProof
    rw [unpack_pack _ hb]
    change (finish (parseFormula (formulaTokens f).length (formulaTokens f)) >>=
      fun g => some (Proof.normalize g)) = some (Proof.normalize f)
    have h := parseFormula_tokens f (formulaTokens f).length [] (Nat.le_refl _)
    rw [append_nil] at h
    rw [h]
    rfl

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
  unfold checkCode
  rw [decodeProof_encode, decodeFormula_encode]

theorem checkCode_decoded {q n : Nat} (h : checkCode q n = true) :
    ∃ p f, decodeProof q = some p ∧ decodeFormula n = some f ∧
      NativeGeometryCore.check p f = true := by
  cases hp : decodeProof q with
  | none =>
    unfold checkCode at h
    rw [hp] at h
    cases hf : decodeFormula n <;> rw [hf] at h <;> cases h
  | some p =>
    cases hf : decodeFormula n with
    | none =>
      unfold checkCode at h
      rw [hp, hf] at h
      cases h
    | some f =>
      refine ⟨p, f, rfl, rfl, ?_⟩
      unfold checkCode at h
      rw [hp, hf] at h
      exact h

theorem checkCode_formula {q : Nat} {f : Formula}
    (h : checkCode q (encodeFormula f) = true) :
    ∃ p, decodeProof q = some p ∧ NativeGeometryCore.check p f = true := by
  obtain ⟨p, g, hp, hg, hc⟩ := checkCode_decoded h
  rw [decodeFormula_encode] at hg
  cases Option.some.inj hg
  exact ⟨p, hp, hc⟩

end Concise.NativeGeometryCodecs
