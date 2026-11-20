import Drk.Papers.Logicality.TraceProofCoding
import Drk.Papers.Logicality.FormulaSubstitutionTrace

/-! Canonical raw-code decoding and the actual numeric result of the finite
certificate checker. Every code denotes finite syntax; acceptance is still
determined by the unchanged executable inference rules. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Mutual coding coverage follows from strict numerical descent, including
the bounded rule's nested list payload. No decoding-totality premise is supplied. -/
theorem traceCoding_surjective (n : ℕ) :
    (∃ p : TraceProof, encodeTraceProof p = n) ∧
      ∃ ps : List TraceProof, encodeTraceChildren ps = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · have hd := Nat.mod_add_div n 7
      have hm := Nat.mod_lt n (by decide : 0 < 7)
      by_cases h0 : n % 7 = 0
      · obtain ⟨p, hp⟩ := encodeNProof_surjective (n / 7)
        exact ⟨.base p, by simp only [encodeTraceProof, hp]; omega⟩
      have hdiv : n / 7 < n := by omega
      have hl := lt_of_le_of_lt (Nat.unpair_left_le (n / 7)) hdiv
      have hr := lt_of_le_of_lt (Nat.unpair_right_le (n / 7)) hdiv
      by_cases h1 : n % 7 = 1
      · obtain ⟨e, he⟩ := encodeEquation_surjective (n / 7).unpair.2
        refine ⟨.closedNotLess (n / 7).unpair.1 e.1 e.2, ?_⟩
        rw [encodeTraceProof]
        change 7 * Nat.pair (n / 7).unpair.1 (encodeEquation e) + 1 = n
        rw [he, Nat.pair_unpair]
        omega
      by_cases h2 : n % 7 = 2
      · obtain ⟨p, hp⟩ := (ih _ hl).1
        obtain ⟨q, hq⟩ := (ih _ hr).1
        exact ⟨.conj p q, by rw [encodeTraceProof, hp, hq, Nat.pair_unpair]; omega⟩
      by_cases h3 : n % 7 = 3
      · obtain ⟨p, hp⟩ := (ih _ hl).1
        obtain ⟨φ, hφ⟩ := encodeNFormula_surjective (n / 7).unpair.2
        exact ⟨.disjLeft p φ, by rw [encodeTraceProof, hp, hφ, Nat.pair_unpair]; omega⟩
      by_cases h4 : n % 7 = 4
      · obtain ⟨φ, hφ⟩ := encodeNFormula_surjective (n / 7).unpair.1
        obtain ⟨q, hq⟩ := (ih _ hr).1
        exact ⟨.disjRight φ q, by rw [encodeTraceProof, hφ, hq, Nat.pair_unpair]; omega⟩
      have hrr := Nat.unpair_right_le (n / 7).unpair.2
      have hrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2
      by_cases h5 : n % 7 = 5
      · obtain ⟨φ, hφ⟩ := encodeNFormula_surjective (n / 7).unpair.2.unpair.2.unpair.1
        obtain ⟨p, hp⟩ := (ih (n / 7).unpair.2.unpair.2.unpair.2 (by omega)).1
        refine ⟨.existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1 φ p, ?_⟩
        rw [encodeTraceProof, hφ, hp, Nat.pair_unpair, Nat.pair_unpair, Nat.pair_unpair]
        omega
      · have hrrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2.unpair.2
        obtain ⟨a, ha⟩ := encodeATerm_surjective (n / 7).unpair.2.unpair.2.unpair.1
        obtain ⟨φ, hφ⟩ := encodeNFormula_surjective (n / 7).unpair.2.unpair.2.unpair.2.unpair.1
        obtain ⟨ps, hps⟩ := (ih (n / 7).unpair.2.unpair.2.unpair.2.unpair.2 (by omega)).2
        refine ⟨.bounded (n / 7).unpair.1 (n / 7).unpair.2.unpair.1 a φ ps, ?_⟩
        rw [encodeTraceProof, ha, hφ, hps, Nat.pair_unpair, Nat.pair_unpair,
          Nat.pair_unpair, Nat.pair_unpair]
        omega
    · by_cases hn : n = 0
      · exact ⟨[], by simp [encodeTraceChildren, hn]⟩
      · have hl := Nat.unpair_left_le (n - 1)
        have hr := Nat.unpair_right_le (n - 1)
        obtain ⟨p, hp⟩ := (ih (n - 1).unpair.1 (by omega)).1
        obtain ⟨ps, hps⟩ := (ih (n - 1).unpair.2 (by omega)).2
        exact ⟨p :: ps, by rw [encodeTraceChildren, hp, hps, Nat.pair_unpair]; omega⟩

theorem encodeTraceProof_surjective : Function.Surjective encodeTraceProof :=
  fun n => (traceCoding_surjective n).1

theorem encodeTraceChildren_surjective : Function.Surjective encodeTraceChildren :=
  fun n => (traceCoding_surjective n).2

theorem decodeTraceProof_total (n : ℕ) : ∃ p, decodeTraceProof n = some p := by
  obtain ⟨p, rfl⟩ := encodeTraceProof_surjective n
  exact ⟨p, decode_encodeTraceProof p⟩

theorem decodeTraceChildren_total (n : ℕ) : ∃ ps, decodeTraceChildren n = some ps := by
  obtain ⟨ps, rfl⟩ := encodeTraceChildren_surjective n
  exact ⟨ps, decode_encodeTraceChildren ps⟩

theorem encode_decodeTraceProof {n : ℕ} {p : TraceProof}
    (h : decodeTraceProof n = some p) : encodeTraceProof p = n := by
  obtain ⟨q, rfl⟩ := encodeTraceProof_surjective n
  have he : q = p := by simpa only [decode_encodeTraceProof, Option.some.injEq] using h
  subst p
  rfl

theorem encode_decodeTraceChildren {n : ℕ} {ps : List TraceProof}
    (h : decodeTraceChildren n = some ps) : encodeTraceChildren ps = n := by
  obtain ⟨qs, rfl⟩ := encodeTraceChildren_surjective n
  have he : qs = ps := by simpa only [decode_encodeTraceChildren, Option.some.injEq] using h
  subst ps
  rfl

theorem decodeTraceProof_iff (n : ℕ) (p : TraceProof) :
    decodeTraceProof n = some p ↔ encodeTraceProof p = n :=
  ⟨encode_decodeTraceProof, fun h => h ▸ decode_encodeTraceProof p⟩

theorem decodeTraceChildren_iff (n : ℕ) (ps : List TraceProof) :
    decodeTraceChildren n = some ps ↔ encodeTraceChildren ps = n :=
  ⟨encode_decodeTraceChildren, fun h => h ▸ decode_encodeTraceChildren ps⟩

/-- Actual checker result: zero rejects, while a positive value records the
inferred formula code plus one. This function is not a new formula atom. -/
def traceProofCheckingCode (code : ℕ) : ℕ :=
  match (decodeTraceProof code).bind inferTraceProof with
  | none => 0
  | some φ => encodeNFormula φ + 1

theorem traceProofCheckingCode_encode (p : TraceProof) :
    traceProofCheckingCode (encodeTraceProof p) =
      match inferTraceProof p with | none => 0 | some φ => encodeNFormula φ + 1 := by
  simp only [traceProofCheckingCode, decode_encodeTraceProof, Option.bind_some]

theorem traceProofCheckingCode_eq_succ_iff (code result : ℕ) :
    traceProofCheckingCode code = result + 1 ↔ checkTraceProofCode code result = true := by
  obtain ⟨p, rfl⟩ := encodeTraceProof_surjective code
  obtain ⟨φ, rfl⟩ := encodeNFormula_surjective result
  rw [traceProofCheckingCode_encode, checkTraceProofCode_encode]
  cases hi : inferTraceProof p with
  | none => simp
  | some ψ => simp only [Nat.add_right_cancel_iff, Option.some.injEq,
      encodeNFormula_injective.eq_iff]

theorem checkTraceProofCode_encoded_iff (code result : ℕ) :
    checkTraceProofCode code result = true ↔
      ∃ p φ, encodeTraceProof p = code ∧ encodeNFormula φ = result ∧ inferTraceProof p = some φ := by
  rw [checkTraceProofCode_iff]
  apply exists_congr
  intro p
  apply exists_congr
  intro φ
  rw [decodeTraceProof_iff, decodeNFormula_eq_some_iff]

theorem encodeTraceProof_conj_left_lt (p q : TraceProof) :
    encodeTraceProof p < encodeTraceProof (.conj p q) := by
  have := Nat.left_le_pair (encodeTraceProof p) (encodeTraceProof q)
  simp only [encodeTraceProof]
  omega

theorem encodeTraceProof_conj_right_lt (p q : TraceProof) :
    encodeTraceProof q < encodeTraceProof (.conj p q) := by
  have := Nat.right_le_pair (encodeTraceProof p) (encodeTraceProof q)
  simp only [encodeTraceProof]
  omega

theorem encodeTraceProof_disjLeft_lt (p : TraceProof) (φ : NFormula) :
    encodeTraceProof p < encodeTraceProof (.disjLeft p φ) := by
  have := Nat.left_le_pair (encodeTraceProof p) (encodeNFormula φ)
  simp only [encodeTraceProof]
  omega

theorem encodeTraceProof_disjRight_lt (φ : NFormula) (p : TraceProof) :
    encodeTraceProof p < encodeTraceProof (.disjRight φ p) := by
  have := Nat.right_le_pair (encodeNFormula φ) (encodeTraceProof p)
  simp only [encodeTraceProof]
  omega

theorem encodeTraceProof_existsIntro_lt (i n : ℕ) (φ : NFormula) (p : TraceProof) :
    encodeTraceProof p < encodeTraceProof (.existsIntro i n φ p) := by
  have h₁ := Nat.right_le_pair (encodeNFormula φ) (encodeTraceProof p)
  have h₂ := Nat.right_le_pair n (Nat.pair (encodeNFormula φ) (encodeTraceProof p))
  have h₃ := Nat.right_le_pair i (Nat.pair n (Nat.pair (encodeNFormula φ) (encodeTraceProof p)))
  simp only [encodeTraceProof]
  omega

theorem encodeTraceChildren_bounded_lt (i k : ℕ) (bound : ATerm)
    (row : NFormula) (children : List TraceProof) :
    encodeTraceChildren children < encodeTraceProof (.bounded i k bound row children) := by
  have h₁ := Nat.right_le_pair (encodeNFormula row) (encodeTraceChildren children)
  have h₂ := Nat.right_le_pair (encodeATerm bound)
    (Nat.pair (encodeNFormula row) (encodeTraceChildren children))
  have h₃ := Nat.right_le_pair k (Nat.pair (encodeATerm bound)
    (Nat.pair (encodeNFormula row) (encodeTraceChildren children)))
  have h₄ := Nat.right_le_pair i (Nat.pair k (Nat.pair (encodeATerm bound)
    (Nat.pair (encodeNFormula row) (encodeTraceChildren children))))
  simp only [encodeTraceProof]
  omega

theorem encodeTraceProof_lt_encodeTraceChildren_of_mem (p : TraceProof)
    (children : List TraceProof) (h : p ∈ children) :
    encodeTraceProof p < encodeTraceChildren children := by
  induction children with
  | nil => simp at h
  | cons q qs ih =>
    have hl := Nat.left_le_pair (encodeTraceProof q) (encodeTraceChildren qs)
    have hr := Nat.right_le_pair (encodeTraceProof q) (encodeTraceChildren qs)
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst p
      simp only [encodeTraceChildren]
      omega
    · have hi := ih h
      simp only [encodeTraceChildren]
      omega

/-- A finite beta-coded tail chain for the actual child-list coding. Every
positive link records a real child code and the exact substituted row result. -/
def TraceChildrenChain (table chain listCode i rowCode length : ℕ) : Prop :=
  Nat.beta chain 0 = listCode ∧ Nat.beta chain length = 0 ∧
    ∀ j, j < length → ∃ head tail,
      Nat.beta chain j = Nat.pair head tail + 1 ∧
      Nat.beta chain (j + 1) = tail ∧
      Nat.beta table head = formulaSubstitutionValue i j rowCode + 1

/-- Reconstruction of exact list syntax from a finite sequence of pair links.
No checker correctness premise is needed to recover the list and table values. -/
theorem traceChildrenPath_reconstruct (table i rowCode start length : ℕ)
    (tails : ℕ → ℕ) (hend : tails length = 0)
    (hsteps : ∀ j, j < length → ∃ head tail,
      tails j = Nat.pair head tail + 1 ∧ tails (j + 1) = tail ∧
      Nat.beta table head = formulaSubstitutionValue i (start + j) rowCode + 1) :
    ∃ children : List TraceProof,
      encodeTraceChildren children = tails 0 ∧ children.length = length ∧
      ∀ j : Fin children.length,
        Nat.beta table (encodeTraceProof children[j]) =
          formulaSubstitutionValue i (start + j) rowCode + 1 := by
  induction length generalizing start tails with
  | zero =>
    refine ⟨[], ?_, rfl, ?_⟩
    · simpa only [encodeTraceChildren] using hend.symm
    · intro j; exact Fin.elim0 j
  | succ length ih =>
    obtain ⟨head, tail, hhead, htail, hvalue⟩ := hsteps 0 (by omega)
    obtain ⟨p, hp⟩ := encodeTraceProof_surjective head
    obtain ⟨ps, hps, hlen, hvalues⟩ := ih (start + 1) (fun j => tails (j + 1))
      (by simpa only [Nat.succ_eq_add_one] using hend) (by
        intro j hj
        obtain ⟨a, b, ha, hb, hv⟩ := hsteps (j + 1) (by omega)
        exact ⟨a, b, ha, hb, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv⟩)
    refine ⟨p :: ps, ?_, by simp [hlen], ?_⟩
    · rw [encodeTraceChildren, hp, hps, htail]
      exact hhead.symm
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [hp] using hvalue
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvalues j

/-- A chain reconstructs every child and every exact numerical substitution.
The soundness premise is used only for strictly smaller child codes. -/
theorem traceChildrenChain_sound (table chain listCode i : ℕ) (row : NFormula) (length : ℕ)
    (hchain : TraceChildrenChain table chain listCode i (encodeNFormula row) length)
    (hchecked : ∀ head, head < listCode → ∀ f,
      Nat.beta table head = f + 1 → checkTraceProofCode head f = true) :
    ∃ children : List TraceProof, encodeTraceChildren children = listCode ∧
      children.length = length ∧ checkTraceChildren i row 0 children = true := by
  obtain ⟨children, hcode, hlen, hvalues⟩ := traceChildrenPath_reconstruct
    table i (encodeNFormula row) 0 length (Nat.beta chain) hchain.2.1 (by simpa using hchain.2.2)
  have hcode' : encodeTraceChildren children = listCode := hcode.trans hchain.1
  refine ⟨children, hcode', hlen, (checkTraceChildren_iff i row 0 children).2 ?_⟩
  intro j
  have hlt : encodeTraceProof children[j] < listCode := by
    rw [← hcode']
    exact encodeTraceProof_lt_encodeTraceChildren_of_mem _ _ (by simp)
  have hv : Nat.beta table (encodeTraceProof children[j]) =
      encodeNFormula (substituteNFormula i j row) + 1 := by
    simpa only [Nat.zero_add, formulaSubstitutionValue_encode] using hvalues j
  have hc := hchecked _ hlt _ hv
  simpa only [Nat.zero_add] using (checkTraceProofCode_encode children[j] _).1 hc

/-- Accepted actual children supply a concrete beta code for all encoded tails,
including the final empty-list code. -/
theorem traceChildrenChain_exists (table i : ℕ) (row : NFormula) (children : List TraceProof)
    (hc : checkTraceChildren i row 0 children = true)
    (htable : ∀ p ∈ children, ∀ φ, inferTraceProof p = some φ →
      Nat.beta table (encodeTraceProof p) = encodeNFormula φ + 1) :
    ∃ chain, TraceChildrenChain table chain (encodeTraceChildren children)
      i (encodeNFormula row) children.length := by
  let values := List.ofFn (fun j : Fin (children.length + 1) =>
    encodeTraceChildren (children.drop j))
  obtain ⟨chain, hlookup⟩ := traceSequence_exists values
  have lookup (j : ℕ) (hj : j ≤ children.length) :
      Nat.beta chain j = encodeTraceChildren (children.drop j) := by
    have hj' : j < values.length := by simp only [values, List.length_ofFn]; omega
    calc
      Nat.beta chain j = values[j] := hlookup ⟨j, hj'⟩
      _ = encodeTraceChildren (children.drop j) := by simp only [values, List.getElem_ofFn]
  refine ⟨chain, ?_, ?_, ?_⟩
  · simpa using lookup 0 (by omega)
  · simpa [encodeTraceChildren] using lookup children.length le_rfl
  · intro j hj
    refine ⟨encodeTraceProof children[j], encodeTraceChildren (children.drop (j + 1)), ?_,
      lookup (j + 1) (by omega), ?_⟩
    · rw [lookup j (by omega), List.drop_eq_getElem_cons hj, encodeTraceChildren]
    · have hi := (checkTraceChildren_iff i row 0 children).1 hc ⟨j, hj⟩
      have hv := htable children[j] (by simp) _ hi
      simpa only [Nat.zero_add, formulaSubstitutionValue_encode] using hv

end Drk.Logicality.NativeArithmetic
