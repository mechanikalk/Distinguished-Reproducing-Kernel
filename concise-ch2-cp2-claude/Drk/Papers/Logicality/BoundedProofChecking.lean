import Drk.Papers.Logicality.QuantifiedProofChecking

/-! A finite syntactic extension of the existing quantified checker. The base
checker and its coding remain unchanged. Explicit order-binder indices preserve
the exact syntax of numeral-substituted trace formulas. Bounded verification
checks every supplied child proof; it does not test formula truth. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Order with a retained binder index, rather than a recomputed fresh index. -/
def lessAt (k : ℕ) (a b : ATerm) : NFormula :=
  .existsReg k (.equal (.plus (.plus a (.ref k)) (.lit 1)) b)

/-- The exact bounded-universal syntax used by the existing trace formulas. -/
def boundedAt (i k : ℕ) (bound : ATerm) (row : NFormula) : NFormula :=
  .neg (.existsReg i (.conj (.neg (lessAt k bound (.ref i))) (.neg row)))

theorem number_lessAt_closed (ρ : ℕ → ℕ) (k : ℕ) (a b : ATerm) (m n : ℕ)
    (ha : closedValue a = some m) (hb : closedValue b = some n) :
    numberFormula ρ (lessAt k a b) ↔ m < n := by
  simp only [lessAt, numberFormula, evalNumber,
    evalNumber_closedValue _ a m ha, evalNumber_closedValue _ b n hb,
    Function.update_self]
  constructor
  · rintro ⟨v, hv⟩; omega
  · intro h; exact ⟨n - m - 1, by omega⟩

theorem number_boundedAt (ρ : ℕ → ℕ) (i k : ℕ) (bound : ATerm)
    (row : NFormula) (B : ℕ) (hb : closedValue bound = some B) (hk : k ≠ i) :
    numberFormula ρ (boundedAt i k bound row) ↔
      ∀ j, j ≤ B → numberFormula (Function.update ρ i j) row := by
  have horder (j : ℕ) :
      numberFormula (Function.update ρ i j) (lessAt k bound (.ref i)) ↔ B < j := by
    simp only [lessAt, numberFormula, evalNumber,
      evalNumber_closedValue _ bound B hb, Function.update_self,
      Function.update_of_ne hk.symm]
    constructor
    · rintro ⟨v, hv⟩; omega
    · intro h; exact ⟨j - B - 1, by omega⟩
  simp only [boundedAt, numberFormula, horder, not_exists, not_and, not_not, Nat.not_lt]

inductive TraceProof where
  | base (p : NProof)
  | closedNotLess (k : ℕ) (a b : ATerm)
  | conj (p q : TraceProof)
  | disjLeft (p : TraceProof) (ψ : NFormula)
  | disjRight (φ : NFormula) (q : TraceProof)
  | existsIntro (i n : ℕ) (body : NFormula) (p : TraceProof)
  | bounded (i k : ℕ) (bound : ATerm) (row : NFormula) (children : List TraceProof)
  deriving Repr

mutual
  /-- Executable inference. The only new leaves compare closed arithmetic terms;
  a bounded rule checks its entire finite list of exact numeral instances. -/
  def inferTraceProof : TraceProof → Option NFormula
    | .base p => inferNProof p
    | .closedNotLess k a b => do
        let m ← closedValue a
        let n ← closedValue b
        if n ≤ m then some (.neg (lessAt k a b)) else none
    | .conj p q => do return .conj (← inferTraceProof p) (← inferTraceProof q)
    | .disjLeft p ψ => do return .disj (← inferTraceProof p) ψ
    | .disjRight φ q => do return .disj φ (← inferTraceProof q)
    | .existsIntro i n body p => do
        let φ ← inferTraceProof p
        if φ = substituteNFormula i n body then some (.existsReg i body) else none
    | .bounded i k bound row children => do
        let B ← closedValue bound
        if k ≠ i ∧ children.length = B + 1 ∧ checkTraceChildren i row 0 children = true
        then some (boundedAt i k bound row) else none
  termination_by p => sizeOf p

  /-- Sequential child checking retains the exact row syntax and numeral index. -/
  def checkTraceChildren (i : ℕ) (row : NFormula) (start : ℕ) : List TraceProof → Bool
    | [] => true
    | p :: ps => decide (inferTraceProof p = some (substituteNFormula i start row)) &&
        checkTraceChildren i row (start + 1) ps
  termination_by ps => sizeOf ps
end

def checkTraceProof (p : TraceProof) (φ : NFormula) : Bool :=
  decide (inferTraceProof p = some φ)

theorem checkTraceProof_iff (p : TraceProof) (φ : NFormula) :
    checkTraceProof p φ = true ↔ inferTraceProof p = some φ := by
  simp only [checkTraceProof, decide_eq_true_eq]

theorem inferTraceProof_base (p : NProof) :
    inferTraceProof (.base p) = inferNProof p := by rw [inferTraceProof]

theorem inferTraceProof_closedNotLess (k : ℕ) (a b : ATerm) (m n : ℕ)
    (ha : closedValue a = some m) (hb : closedValue b = some n) (hle : n ≤ m) :
    inferTraceProof (.closedNotLess k a b) = some (.neg (lessAt k a b)) := by
  simp [inferTraceProof, ha, hb, hle]

theorem checkTraceChildren_iff (i : ℕ) (row : NFormula) (start : ℕ)
    (children : List TraceProof) :
    checkTraceChildren i row start children = true ↔
      ∀ j : Fin children.length,
        inferTraceProof children[j] = some (substituteNFormula i (start + j) row) := by
  induction children generalizing start with
  | nil => simp [checkTraceChildren]
  | cons p ps ih =>
    simp only [checkTraceChildren, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hp, hps⟩ j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hp
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hps j
    · intro h
      constructor
      · simpa using h 0
      · intro j
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h j.succ

theorem inferTraceProof_bounded (i k : ℕ) (bound : ATerm) (row : NFormula)
    (children : List TraceProof) (B : ℕ) (hb : closedValue bound = some B)
    (hk : k ≠ i) (hlen : children.length = B + 1)
    (hchildren : ∀ j : Fin children.length,
      inferTraceProof children[j] = some (substituteNFormula i j row)) :
    inferTraceProof (.bounded i k bound row children) = some (boundedAt i k bound row) := by
  have hc : checkTraceChildren i row 0 children = true :=
    (checkTraceChildren_iff i row 0 children).2 (by simpa using hchildren)
  simp [inferTraceProof, hb, hk, hlen, hc]

/-- Every accepted finite certificate proves its actual inferred formula. No
truth predicate is inspected by the verifier. -/
theorem inferTraceProof_sound_number (p : TraceProof) (φ : NFormula)
    (h : inferTraceProof p = some φ) (ρ : ℕ → ℕ) : numberFormula ρ φ := by
  cases p with
  | base p => exact inferNProof_sound_number p φ (by simpa [inferTraceProof] using h) ρ
  | closedNotLess k a b =>
    cases ha : closedValue a with
    | none => simp [inferTraceProof, ha] at h
    | some m =>
      cases hb : closedValue b with
      | none => simp [inferTraceProof, ha, hb] at h
      | some n =>
        by_cases hle : n ≤ m
        · have he : NFormula.neg (lessAt k a b) = φ := by
            simpa [inferTraceProof, ha, hb, hle] using h
          subst φ
          exact fun hn => (Nat.not_lt_of_ge hle) ((number_lessAt_closed ρ k a b m n ha hb).1 hn)
        · simp [inferTraceProof, ha, hb, hle] at h
  | conj p q =>
    cases hp : inferTraceProof p <;> cases hq : inferTraceProof q <;>
      simp [inferTraceProof, hp, hq] at h
    subst φ
    exact ⟨inferTraceProof_sound_number p _ hp ρ, inferTraceProof_sound_number q _ hq ρ⟩
  | disjLeft p ψ =>
    cases hp : inferTraceProof p <;> simp [inferTraceProof, hp] at h
    subst φ
    exact Or.inl (inferTraceProof_sound_number p _ hp ρ)
  | disjRight ψ p =>
    cases hp : inferTraceProof p <;> simp [inferTraceProof, hp] at h
    subst φ
    exact Or.inr (inferTraceProof_sound_number p _ hp ρ)
  | existsIntro i n body p =>
    cases hp : inferTraceProof p with
    | none => simp [inferTraceProof, hp] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by simpa [inferTraceProof, hp, hs] using h
        subst φ
        exact ⟨n, (number_substituteNFormula ρ i n body).1
          (by simpa only [← hs] using inferTraceProof_sound_number p ψ hp ρ)⟩
      · simp [inferTraceProof, hp, hs] at h
  | bounded i k bound row children =>
    cases hb : closedValue bound with
    | none => simp [inferTraceProof, hb] at h
    | some B =>
      by_cases hc : k ≠ i ∧ children.length = B + 1 ∧ checkTraceChildren i row 0 children = true
      · have he : boundedAt i k bound row = φ := by simpa [inferTraceProof, hb, hc] using h
        subst φ
        apply (number_boundedAt ρ i k bound row B hb hc.1).2
        intro j hj
        have hj' : j < children.length := by omega
        have hp := (checkTraceChildren_iff i row 0 children).1 hc.2.2 ⟨j, hj'⟩
        have hp' : inferTraceProof children[j] = some (substituteNFormula i j row) := by
          simpa using hp
        exact (number_substituteNFormula ρ i j row).1
          (inferTraceProof_sound_number children[j] _ hp' ρ)
      · simp [inferTraceProof, hb, hc] at h
termination_by sizeOf p
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals try omega
  have hs : sizeOf children[j] < sizeOf children := List.sizeOf_lt_of_mem (by simp)
  omega

theorem checkTraceProof_sound_number (p : TraceProof) (φ : NFormula)
    (h : checkTraceProof p φ = true) (ρ : ℕ → ℕ) : numberFormula ρ φ :=
  inferTraceProof_sound_number p φ ((checkTraceProof_iff p φ).1 h) ρ

theorem checkTraceProof_base (p : NProof) (φ : NFormula) :
    checkTraceProof (.base p) φ = true ↔ inferNProof p = some φ := by
  rw [checkTraceProof_iff, inferTraceProof_base]

theorem checkNProof_traceEmbedding (pCode : ℕ) (φ : NFormula)
    (h : checkNProof pCode (encodeNFormula φ) = true) :
    ∃ p : TraceProof, checkTraceProof p φ = true := by
  obtain ⟨p, ψ, hp, hψ, hi⟩ := (checkNProof_iff pCode (encodeNFormula φ)).1 h
  have he : ψ = φ := by simpa only [decode_encodeNFormula, Option.some.injEq] using hψ.symm
  subst ψ
  exact ⟨.base p, (checkTraceProof_base p φ).2 hi⟩

/-- Interpretation uses the same complete prepared state and existing native
formula bridge as the base checker. No new model or admission premise is added. -/
theorem inferTraceProof_sound {compact : Bool} (s : (datum compact).State)
    (p : TraceProof) (φ : NFormula) (h : inferTraceProof p = some φ) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) φ :=
  (nativeFormula_prepare s ρ φ).2 (inferTraceProof_sound_number p φ h ρ)

theorem checkTraceProof_sound {compact : Bool} (s : (datum compact).State)
    (p : TraceProof) (φ : NFormula) (h : checkTraceProof p φ = true) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) φ :=
  inferTraceProof_sound s p φ ((checkTraceProof_iff p φ).1 h) ρ

end Drk.Logicality.NativeArithmetic
