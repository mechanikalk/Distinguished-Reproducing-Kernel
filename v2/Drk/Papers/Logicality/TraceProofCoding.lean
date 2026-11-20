import Drk.Papers.Logicality.BoundedProofChecking

/-! Effective natural-number coding for the finite trace-certificate extension.
The previous NProof syntax and checker remain unchanged. Decoding is recursive
on strictly smaller numbers and checking compares the actual inferred formula.
This does not provide an arithmetic graph or self-representation for TraceProof. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

mutual
  /-- Seven explicit certificate constructors, with the existing base proof and
  formula encodings retained inside their payloads. -/
  def encodeTraceProof : TraceProof → ℕ
    | .base p => 7 * encodeNProof p
    | .closedNotLess k a b => 7 * Nat.pair k (encodeEquation (a, b)) + 1
    | .conj p q => 7 * Nat.pair (encodeTraceProof p) (encodeTraceProof q) + 2
    | .disjLeft p ψ => 7 * Nat.pair (encodeTraceProof p) (encodeNFormula ψ) + 3
    | .disjRight φ q => 7 * Nat.pair (encodeNFormula φ) (encodeTraceProof q) + 4
    | .existsIntro i n body p =>
        7 * Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p))) + 5
    | .bounded i k bound row children =>
        7 * Nat.pair i (Nat.pair k (Nat.pair (encodeATerm bound)
          (Nat.pair (encodeNFormula row) (encodeTraceChildren children)))) + 6
  termination_by p => sizeOf p

  /-- Zero is the empty list; a nonempty list stores its head and tail plus one. -/
  def encodeTraceChildren : List TraceProof → ℕ
    | [] => 0
    | p :: ps => Nat.pair (encodeTraceProof p) (encodeTraceChildren ps) + 1
  termination_by ps => sizeOf ps
end

mutual
  def decodeTraceProof (n : ℕ) : Option TraceProof :=
    if n % 7 = 0 then do return .base (← decodeNProof (n / 7))
    else if n % 7 = 1 then do
      let e ← decodeEquation (n / 7).unpair.2
      return .closedNotLess (n / 7).unpair.1 e.1 e.2
    else if n % 7 = 2 then do
      return .conj (← decodeTraceProof (n / 7).unpair.1) (← decodeTraceProof (n / 7).unpair.2)
    else if n % 7 = 3 then do
      return .disjLeft (← decodeTraceProof (n / 7).unpair.1) (← decodeNFormula (n / 7).unpair.2)
    else if n % 7 = 4 then do
      return .disjRight (← decodeNFormula (n / 7).unpair.1) (← decodeTraceProof (n / 7).unpair.2)
    else if n % 7 = 5 then do
      return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
        (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
        (← decodeTraceProof (n / 7).unpair.2.unpair.2.unpair.2)
    else if n % 7 = 6 then do
      return .bounded (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
        (← decodeATerm (n / 7).unpair.2.unpair.2.unpair.1)
        (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.2.unpair.1)
        (← decodeTraceChildren (n / 7).unpair.2.unpair.2.unpair.2.unpair.2)
    else none
  termination_by n
  decreasing_by
    all_goals have hl := Nat.unpair_left_le (n / 7)
    all_goals have hr := Nat.unpair_right_le (n / 7)
    all_goals have hrr := Nat.unpair_right_le (n / 7).unpair.2
    all_goals have hrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2
    all_goals have hrrrr := Nat.unpair_right_le (n / 7).unpair.2.unpair.2.unpair.2
    all_goals omega

  def decodeTraceChildren (n : ℕ) : Option (List TraceProof) :=
    if n = 0 then some [] else do
      return (← decodeTraceProof (n - 1).unpair.1) ::
        (← decodeTraceChildren (n - 1).unpair.2)
  termination_by n
  decreasing_by
    all_goals have hl := Nat.unpair_left_le (n - 1)
    all_goals have hr := Nat.unpair_right_le (n - 1)
    all_goals omega
end

mutual
  theorem decode_encodeTraceProof (p : TraceProof) :
      decodeTraceProof (encodeTraceProof p) = some p := by
    cases p with
    | base p =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [decode_encodeNProof]
    | closedNotLess k a b =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeEquation]
    | conj p q =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeTraceProof p, decode_encodeTraceProof q]
    | disjLeft p ψ =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeTraceProof p, decode_encodeNFormula]
    | disjRight φ q =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeNFormula, decode_encodeTraceProof q]
    | existsIntro i n body p =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeNFormula, decode_encodeTraceProof p]
    | bounded i k bound row children =>
      rw [encodeTraceProof, decodeTraceProof]
      simp [Nat.add_mod, Nat.mul_add_div, decode_encodeATerm,
        decode_encodeNFormula, decode_encodeTraceChildren children]
  termination_by sizeOf p
  decreasing_by
    all_goals simp_wf
    all_goals omega

  theorem decode_encodeTraceChildren (children : List TraceProof) :
      decodeTraceChildren (encodeTraceChildren children) = some children := by
    cases children with
    | nil => simp [encodeTraceChildren, decodeTraceChildren]
    | cons p ps =>
      rw [encodeTraceChildren, decodeTraceChildren]
      simp [decode_encodeTraceProof p, decode_encodeTraceChildren ps]
  termination_by sizeOf children
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

theorem encodeTraceProof_injective : Function.Injective encodeTraceProof := by
  intro p q h
  simpa only [decode_encodeTraceProof, Option.some.injEq] using congrArg decodeTraceProof h

theorem encodeTraceChildren_injective : Function.Injective encodeTraceChildren := by
  intro ps qs h
  simpa only [decode_encodeTraceChildren, Option.some.injEq] using congrArg decodeTraceChildren h

/-- Raw codes are decoded before the same exact syntactic verifier is run. -/
def checkTraceProofCode (proofCode formulaCode : ℕ) : Bool :=
  match decodeTraceProof proofCode, decodeNFormula formulaCode with
  | some p, some φ => checkTraceProof p φ
  | _, _ => false

theorem checkTraceProofCode_encode (p : TraceProof) (φ : NFormula) :
    checkTraceProofCode (encodeTraceProof p) (encodeNFormula φ) = true ↔
      inferTraceProof p = some φ := by
  simp only [checkTraceProofCode, decode_encodeTraceProof, decode_encodeNFormula, checkTraceProof_iff]

theorem checkTraceProofCode_iff (proofCode formulaCode : ℕ) :
    checkTraceProofCode proofCode formulaCode = true ↔
      ∃ p φ, decodeTraceProof proofCode = some p ∧ decodeNFormula formulaCode = some φ ∧
        inferTraceProof p = some φ := by
  cases hp : decodeTraceProof proofCode <;> cases hf : decodeNFormula formulaCode <;>
    simp [checkTraceProofCode, hp, hf, checkTraceProof_iff]

theorem checkTraceProofCode_sound_number (proofCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode proofCode (encodeNFormula φ) = true) (ρ : ℕ → ℕ) :
    numberFormula ρ φ := by
  obtain ⟨p, ψ, _, hd, hi⟩ := (checkTraceProofCode_iff _ _).1 h
  have he : φ = ψ := by simpa only [decode_encodeNFormula, Option.some.injEq] using hd
  subst ψ
  exact inferTraceProof_sound_number p φ hi ρ

theorem checkTraceProofCode_sound {compact : Bool} (s : (datum compact).State)
    (proofCode : ℕ) (φ : NFormula) (h : checkTraceProofCode proofCode (encodeNFormula φ) = true)
    (ρ : ℕ → ℕ) : NativeFormula (prepareRegisters s ρ) φ :=
  (nativeFormula_prepare s ρ φ).2 (checkTraceProofCode_sound_number proofCode φ h ρ)

theorem checkNProof_traceCodeEmbedding (pCode : ℕ) (φ : NFormula)
    (h : checkNProof pCode (encodeNFormula φ) = true) :
    ∃ qCode, checkTraceProofCode qCode (encodeNFormula φ) = true := by
  obtain ⟨p, hp⟩ := checkNProof_traceEmbedding pCode φ h
  exact ⟨encodeTraceProof p, (checkTraceProofCode_encode p φ).2 ((checkTraceProof_iff p φ).1 hp)⟩

end Drk.Logicality.NativeArithmetic
