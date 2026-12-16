import SearchCore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTraceChecker

/-- One common budget suffices for every existential witness used.
    There is no bound on the original universal ranges. -/
def scReal (ρ : Nat → Nat) (φ : NFormula) : Prop :=
  ∃ B, numberFormula ρ (scFin_cut B φ)

theorem scReal_sound (ρ : Nat → Nat) {φ : NFormula} (h : Supported φ) :
    scReal ρ φ → numberFormula ρ φ :=
  fun ⟨B,t⟩ => scFin_cut_sound h B ρ t

theorem scReal_conj (ρ : Nat → Nat) {a b : NFormula} (sa : Supported a) (sb : Supported b) :
    scReal ρ (.conj a b) ↔ scReal ρ a ∧ scReal ρ b := by
  constructor
  · rintro ⟨B,left,right⟩
    exact ⟨⟨B,left⟩,⟨B,right⟩⟩
  rintro ⟨⟨K,left⟩,⟨L,right⟩⟩
  exact ⟨K+L,scFin_cut_mono sa (Nat.le_add_right K L) ρ left,
    scFin_cut_mono sb (Nat.le_add_left L K) ρ right⟩

theorem scReal_disj (ρ : Nat → Nat) {a b : NFormula} (_sa : Supported a) (_sb : Supported b) :
    scReal ρ (.disj a b) ↔ scReal ρ a ∨ scReal ρ b := by
  constructor
  · rintro ⟨B,t⟩
    change numberFormula ρ (scFin_cut B a) ∨ numberFormula ρ (scFin_cut B b) at t
    exact Or.imp (fun ha => ⟨B,ha⟩) (fun hb => ⟨B,hb⟩) t
  rintro (⟨B,t⟩|⟨B,t⟩)
  · exact ⟨B,Or.inl t⟩
  exact ⟨B,Or.inr t⟩

theorem scReal_exists (ρ : Nat → Nat) (i : Nat) {row : NFormula} (hs : Supported row) :
    scReal ρ (.existsReg i row) ↔ ∃ n, scReal (Function.update ρ i n) row := by
  constructor
  · rintro ⟨B,n,_,t⟩
    exact ⟨n,B,t⟩
  rintro ⟨n,B,t⟩
  have guard := (scFin_limit ρ i n i.succ (.lit (n+B)) (Nat.succ_ne_self i)
    List.not_mem_nil List.not_mem_nil).mpr (Nat.le_add_right n B)
  exact ⟨n+B,n,guard,scFin_cut_mono hs (Nat.le_add_left B n) _ t⟩

/-- Finite tests let us recover each child positively. In the other
    direction the finitely many child budgets have a single ceiling. -/
theorem scReal_bounded (ρ : Nat → Nat) (i k : Nat) (b : ATerm) {row : NFormula}
    (ne : k ≠ i) (hi : i ∉ termRegisters b) (hk : k ∉ termRegisters b) (hs : Supported row) :
    scReal ρ (boundedAt i k b row) ↔
      ∀ n, n ≤ evalNumber ρ b → scReal (Function.update ρ i n) row := by
  constructor
  · rintro ⟨B,t⟩ n le
    have nn := (scFin_bound ρ i k b (scFin_cut B row) ne hi hk).mp t n le
    exact ⟨B,scFin_decided (scFin_eval_iff (scFin_cut_row hs B) _) nn⟩
  intro rows
  have each (n : Nat) (lt : n < (evalNumber ρ b).succ) :
      ∃ K, ∀ B, K ≤ B → numberFormula (Function.update ρ i n) (scFin_cut B row) := by
    obtain ⟨K,t⟩ := rows n (Nat.le_of_lt_succ lt)
    exact ⟨K,fun _ le => scFin_cut_mono hs le _ t⟩
  obtain ⟨K,all⟩ := scFin_joint (fun A => A) (fun t => t) (fun t f => f t)
    (fun n B => numberFormula (Function.update ρ i n) (scFin_cut B row))
    (evalNumber ρ b).succ each
  refine ⟨K,(scFin_bound ρ i k b (scFin_cut K row) ne hi hk).mpr ?_⟩
  exact fun n le deny => deny (all K (Nat.le_refl _) n (Nat.lt_succ_of_le le))

/-- On guarded rows, the old interpretation already supplies positive
    bounded instances because the row test decides every such instance. -/
theorem scReal_finite (ρ : Nat → Nat) {φ : NFormula} (h : scFin_Row φ) :
    scReal ρ φ ↔ numberFormula ρ φ := by
  refine ⟨scReal_sound ρ (scFin_support h),?_⟩
  induction h generalizing ρ with
  | equal a b | notEqual a b | notLess _ a b _ _ => exact fun t => ⟨0,t⟩
  | conj a b ha hb =>
    exact fun t => (scReal_conj ρ (scFin_support a) (scFin_support b)).mpr ⟨ha ρ t.1,hb ρ t.2⟩
  | disj a b ha hb =>
    exact fun t => (scReal_disj ρ (scFin_support a) (scFin_support b)).mpr
      (Or.imp (ha ρ) (hb ρ) t)
  | @guarded i k b row ne _ hk h ih =>
    rintro ⟨n,g,t⟩
    have guard : Supported (.neg (lessAt k b (.ref i))) := .notLess _ _ _ hk (scFin_ref ne)
    have body := scFin_support h
    exact (scReal_exists ρ i (.conj guard body)).mpr
      ⟨n,(scReal_conj _ guard body).mpr ⟨⟨0,g⟩,ih _ t⟩⟩
  | @bounded i k b row ne hi hk h ih =>
    intro t
    have children := (scFin_bound ρ i k b row ne hi hk).mp t
    exact (scReal_bounded ρ i k b ne hi hk (scFin_support h)).mpr
      (fun n le => ih _ (scFin_decided (scFin_eval_iff h _) (children n le)))

/-- The witness budget can be read back from the accepted proof itself. -/
theorem scReal_trace (ρ : Nat → Nat) {φ : NFormula} (hs : Supported φ)
    (hc : formulaRegisters φ = []) :
    scReal ρ φ ↔ ∃ p : TraceProof, infer p = some φ := by
  constructor
  · rintro ⟨B,t⟩
    exact scCap_trace ρ φ hs hc B t
  rintro ⟨p,h⟩
  exact ⟨scTrace_weight p,scTrace_budget p φ h hs ρ _ (Nat.le_refl _)⟩

/- The original guarded fragment and its two inclusion proofs,
   reproduced from legacy/scope.txt, lines 993–1027. -/
/-- Only the rows below bounded universals need to be finite.
    Other existential witnesses are supplied by the truth hypothesis. -/
inductive scFin_Wide : NFormula → Prop where
  | equal (a b : ATerm) : scFin_Wide (.equal a b)
  | notEqual (a b : ATerm) : scFin_Wide (.neg (.equal a b))
  | notLess (k : Nat) (a b : ATerm)
      (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
      scFin_Wide (.neg (lessAt k a b))
  | conj {a b : NFormula} : scFin_Wide a → scFin_Wide b → scFin_Wide (.conj a b)
  | disj {a b : NFormula} : scFin_Wide a → scFin_Wide b → scFin_Wide (.disj a b)
  | existsReg (i : Nat) {body : NFormula} : scFin_Wide body → scFin_Wide (.existsReg i body)
  | bounded (i k : Nat) (bound : ATerm) {row : NFormula}
      (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
      scFin_Row row → scFin_Wide (boundedAt i k bound row)

theorem scFin_widen {φ : NFormula} (h : scFin_Row φ) : scFin_Wide φ := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb => exact .notLess k a b ha hb
  | conj _ _ ha hb => exact .conj ha hb
  | disj _ _ ha hb => exact .disj ha hb
  | guarded i k b ne hi hk _ h =>
    exact .existsReg i (.conj (.notLess _ _ _ hk (scFin_ref ne)) h)
  | bounded i k b ne hi hk h _ => exact .bounded _ _ _ ne hi hk h

theorem scFin_supported {φ : NFormula} (h : scFin_Wide φ) : Supported φ := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb => exact .notLess k a b ha hb
  | conj _ _ ha hb => exact .conj ha hb
  | disj _ _ ha hb => exact .disj ha hb
  | existsReg i _ h => exact .existsReg i h
  | bounded i k b ne hi hk h => exact .bounded _ _ _ ne hi hk (scFin_support h)

/-- On this entire fragment the original truth predicate already
    supplies a shared budget, including under free assignments. -/
theorem scReal_wide (ρ : Nat → Nat) {φ : NFormula} (h : scFin_Wide φ) :
    scReal ρ φ ↔ numberFormula ρ φ := by
  refine ⟨scReal_sound ρ (scFin_supported h),?_⟩
  induction h generalizing ρ with
  | equal a b | notEqual a b | notLess _ a b _ _ => exact fun t => ⟨0,t⟩
  | conj a b ha hb =>
    exact fun t => (scReal_conj ρ (scFin_supported a) (scFin_supported b)).mpr
      ⟨ha ρ t.1,hb ρ t.2⟩
  | disj a b ha hb =>
    exact fun t => (scReal_disj ρ (scFin_supported a) (scFin_supported b)).mpr
      (Or.imp (ha ρ) (hb ρ) t)
  | existsReg i a ih =>
    exact fun ⟨n,t⟩ => (scReal_exists ρ i (scFin_supported a)).mpr ⟨n,ih _ t⟩
  | bounded i k b ne hi hk h =>
    exact (scReal_finite ρ (.bounded i k b ne hi hk h)).mpr

theorem scFin_derivation (ρ : Nat → Nat)
    (φ : NFormula) (hs : scFin_Wide φ) (hc : formulaRegisters φ = [])
    (ht : numberFormula ρ φ) : ∃ p : TraceProof, infer p = some φ := by
  exact (scReal_trace ρ (scFin_supported hs) hc).mp ((scReal_wide ρ hs).mpr ht)

theorem scFin_complete (ρ : Nat → Nat)
    (φ : NFormula) (hc : formulaClosed φ = true) (hw : scFin_Wide φ)
    (ht : numberFormula ρ φ) : ∃ p : TraceProof, infer p = some φ :=
  scFin_derivation ρ φ hw ((scClean_closed φ).mp hc) ht

#print axioms scFin_Wide
#print axioms scFin_widen
#print axioms scFin_supported
#print axioms scReal_wide
#print axioms scFin_derivation
#print axioms scFin_complete
#print axioms scReal
#print axioms scReal_sound
#print axioms scReal_conj
#print axioms scReal_disj
#print axioms scReal_exists
#print axioms scReal_bounded
#print axioms scReal_finite
#print axioms scReal_trace
end Concise.ConstructiveScope
