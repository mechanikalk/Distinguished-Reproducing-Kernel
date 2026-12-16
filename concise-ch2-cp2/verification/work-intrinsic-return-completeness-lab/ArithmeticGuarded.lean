import ArithmeticConstruct

/-! A fragment of the original checker where truth gives an actual trace.
    Bounded rows are encoded negatively, so witnesses below those rows
    need explicit bounds. Outside such rows, witnesses can be unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

/-- In this grammar each existential has an upper bound in its own formula.
    Bounds may use surrounding registers. -/
inductive Guarded : Plan → Prop where
  | equal (a b : ATerm) : Guarded (.equal a b)
  | notEqual (a b : ATerm) : Guarded (.notEqual a b)
  | notLess (k a b ha hb) : Guarded (.notLess k a b ha hb)
  | conj {p q} : Guarded p → Guarded q → Guarded (.conj p q)
  | disj {p q} : Guarded p → Guarded q → Guarded (.disj p q)
  | bounded (i k b ne hi hk) {p} : Guarded p → Guarded (.bounded i k b ne hi hk p)
  | witness (i k b) (hi : i ∉ termRegisters b) (hk hr) {p} : Guarded p →
      Guarded (.existsReg i (.conj (.notLess k b (.ref i) hk hr) p))

/-- One cutoff suffices, even before we know whether this plan succeeds. -/
theorem Guarded.cutoff {p : Plan} (h : Guarded p) (ρ : Nat → Nat) :
    ∃ B, p.sat ρ → p.box ρ B := by
  induction h generalizing ρ with
  | equal | notEqual | notLess => exact ⟨0, fun x => x⟩
  | @conj p q _ _ hp hq =>
    obtain ⟨i,hi⟩ := hp ρ
    obtain ⟨j,hj⟩ := hq ρ
    exact ⟨i+j,fun g => ⟨p.extend (Nat.le_add_right i j) (hi g.1),
      q.extend (Nat.le_add_left j i) (hj g.2)⟩⟩
  | @disj p q _ _ hp hq =>
    obtain ⟨i,hi⟩ := hp ρ
    obtain ⟨j,hj⟩ := hq ρ
    refine ⟨i+j,?_⟩
    rintro (g|g)
    · exact .inl (p.extend (Nat.le_add_right i j) (hi g))
    exact .inr (q.extend (Nat.le_add_left j i) (hj g))
  | @bounded i k b ne hi hk p _ ih =>
    obtain ⟨B,hB⟩ := uniform
      (fun n m => p.sat (Function.update ρ i n) → p.box (Function.update ρ i n) m)
      (fun _ _ _ le f t => p.extend le (f t)) (evalNumber ρ b) (fun _ _ => ih _)
    exact ⟨B,fun t n hn => hB n hn (t n hn)⟩
  | @witness i k b hi hk hr p _ ih =>
    obtain ⟨B,hB⟩ := uniform
      (fun n m => p.sat (Function.update ρ i n) → p.box (Function.update ρ i n) m)
      (fun _ _ _ le f t => p.extend le (f t)) (evalNumber ρ b) (fun _ _ => ih _)
    refine ⟨evalNumber ρ b + B,?_⟩
    rintro ⟨n,_,le,t⟩
    have hn : n ≤ evalNumber ρ b := by
      change Function.update ρ i n i ≤ evalNumber (Function.update ρ i n) b at le
      rw [Function.update_self,term_absent b ρ i n hi] at le
      exact le
    exact ⟨n,Nat.le_trans hn (Nat.le_add_right _ B),le,
      p.extend (Nat.le_add_left B _) (hB n hn t)⟩

theorem Guarded.reflect {p : Plan} (h : Guarded p) (ρ : Nat → Nat) :
    (¬¬ numberFormula ρ p.form) → p.sat ρ := by
  intro nn
  obtain ⟨B,cut⟩ := h.cutoff ρ
  cases p.check ρ B with
  | isTrue yes => exact (p.bounded_iff ρ).mpr ⟨B,yes⟩
  | isFalse no => exact False.elim (nn fun t => p.weak ρ t (fun s => no (cut s)))

/-- Unrestricted witnesses are permitted until a negatively encoded row. -/
def Plan.guardedRows : Plan → Prop
  | .equal .. | .notEqual .. | .notLess .. => True
  | .conj p q | .disj p q => p.guardedRows ∧ q.guardedRows
  | .existsReg _ p => p.guardedRows
  | .bounded _ _ _ _ _ _ p => Guarded p

theorem Plan.positive_guarded (p : Plan) (rows : p.guardedRows) (ρ : Nat → Nat) :
    numberFormula ρ p.form → p.sat ρ := by
  induction p generalizing ρ with
  | equal | notEqual => exact fun t => t
  | notLess k a b ha hb => exact (not_less_iff ρ k a b ha hb).mp
  | conj p q hp hq => exact fun t => ⟨hp rows.1 ρ t.1,hq rows.2 ρ t.2⟩
  | disj p q hp hq =>
    rintro (t|t)
    · exact .inl (hp rows.1 ρ t)
    exact .inr (hq rows.2 ρ t)
  | existsReg i p hp =>
    rintro ⟨j,t⟩
    exact ⟨j,.intro,hp rows _ t⟩
  | bounded i k b ne hi hk p _ =>
    intro t j hj
    exact Guarded.reflect (p := p) rows _ (fun no =>
      t ⟨j,(gate ρ i k b ne hi hk j).mpr hj,no⟩)

/-- The original truth, the monotone search and the checked proof tree agree
    on closed formulas of this fragment, without assuming Markov's principle. -/
theorem Plan.complete_guarded (p : Plan) (rows : p.guardedRows)
    (closed : formulaRegisters p.form = []) (ρ : Nat → Nat) :
    (numberFormula ρ p.form ↔ ∃ B, p.test ρ B = true) ∧
    (numberFormula ρ p.form ↔ ∃ t : TraceProof, infer t = some p.form) :=
  ⟨⟨fun t => (p.search_iff ρ).mpr (p.positive_guarded rows ρ t),
    fun s => p.sound ρ ((p.search_iff ρ).mp s)⟩,
   ⟨fun t => p.derive ρ closed (p.positive_guarded rows ρ t),
    fun ⟨t,h⟩ => trace_sound t _ h ρ⟩⟩

#print axioms Guarded
#print axioms Guarded.cutoff
#print axioms Guarded.reflect
#print axioms Plan.guardedRows
#print axioms Plan.positive_guarded
#print axioms Plan.complete_guarded
end Concise.ConstructiveScope.ArithmeticSearch
