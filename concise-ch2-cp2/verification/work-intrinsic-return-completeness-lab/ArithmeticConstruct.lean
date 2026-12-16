import ArithmeticSearch
import ArithmeticSub

/-! Construct an actual checked trace from positive arithmetic evidence.
    Unbounded existential witnesses are allowed at any depth, including
    under nested bounded rows. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness


theorem Plan.derive (p : Plan) (ρ : Nat → Nat)
    (closed : formulaRegisters p.form = []) (truth : p.sat ρ) :
    ∃ t : TraceProof, infer t = some p.form := by
  suffices gen : ∀ n (q : Plan), formulaNodes q.form = n →
      formulaRegisters q.form = [] → q.sat ρ →
      ∃ t : TraceProof, infer t = some q.form from
    gen _ p rfl closed truth
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih q hn hc ht
  subst n
  cases q with
  | equal a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact ⟨_,scClean_equal ρ a b ca cb ht⟩
  | notEqual a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact ⟨_,scClean_unequal ρ a b ca cb ht⟩
  | notLess k a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil ((scClean_lessRegs ha hb).symm.trans hc)
    have va := closedValue_of_registers_nil_clean ρ a ca
    have vb := closedValue_of_registers_nil_clean ρ b cb
    exact ⟨_,infer_closed_of_values k a b _ _ va vb ht⟩
  | conj a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a.form) (ys := formulaRegisters b.form) hc
    obtain ⟨pa,ea⟩ := ih _
      (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a.form) (formulaNodes b.form))) a rfl ca ht.1
    obtain ⟨pb,eb⟩ := ih _
      (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b.form) (formulaNodes a.form))) b rfl cb ht.2
    exact ⟨.conj pa pb,by rw [infer_conj,ea,eb]; rfl⟩
  | disj a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a.form) (ys := formulaRegisters b.form) hc
    rcases ht with x | y
    · obtain ⟨pa,ea⟩ := ih _
        (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a.form) (formulaNodes b.form))) a rfl ca x
      exact ⟨.disjLeft pa b.form,by rw [infer_left,ea]; rfl⟩
    obtain ⟨pb,eb⟩ := ih _
      (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b.form) (formulaNodes a.form))) b rfl cb y
    exact ⟨.disjRight a.form pb,by rw [infer_right,eb]; rfl⟩
  | existsReg i a =>
    obtain ⟨j,_,hj⟩ := ht
    have cs := (formulaRegisters_substitute_clean i j a.form).trans hc
    have ts := a.instantiate ρ i j hj
    obtain ⟨t,h⟩ := ih _ (Nat.lt_succ_self (formulaNodes a.form)) (a.sub i j)
      (by rw [a.sub_form,formulaNodes_substitute_clean]) (by rw [a.sub_form]; exact cs) ts
    rw [a.sub_form] at h
    refine ⟨.existsIntro i j a.form t,?_⟩
    rw [infer_exists,h]
    exact if_pos (Eq.refl (substituteNFormula i j a.form))
  | bounded i k b ne hi hk a =>
    obtain ⟨cb,cr⟩ := scClean_nil ((scClean_boundRegs a.form ne hi hk).symm.trans hc)
    let B := evalNumber ρ b
    have hb : closedValue b = some B := closedValue_of_registers_nil_clean ρ b cb
    have smaller : formulaNodes a.form < formulaNodes (boundedAt i k b a.form) := by
      have g := Nat.le_add_left (formulaNodes a.form + 1) (formulaNodes (.neg (lessAt k b (.ref i))))
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt g))
    have each (j : Nat) (hj : j < B+1) :
        ∃ t : TraceProof, infer t = some (substituteNFormula i j a.form) := by
      have cs := (formulaRegisters_substitute_clean i j a.form).trans cr
      have ts := a.instantiate ρ i j (ht j (Nat.le_of_lt_succ hj))
      rw [← a.sub_form]
      exact ih _ smaller (a.sub i j)
        (by rw [a.sub_form,formulaNodes_substitute_clean]) (by rw [a.sub_form]; exact cs) ts
    obtain ⟨children,len,check⟩ := children_from_derivations i a.form 0 (B+1)
      (fun j hj => by rw [Nat.zero_add]; exact each j hj)
    refine ⟨.bounded i k b a.form children,?_⟩
    rw [infer_bounded,hb]
    change (if k ≠ i ∧ children.length = B+1 ∧ checkChildren i a.form 0 children = true
      then some (boundedAt i k b a.form) else none) = _
    exact if_pos ⟨ne,len,check⟩

theorem Plan.derive_test (p : Plan) (ρ : Nat → Nat) (closed : formulaRegisters p.form = [])
    (B : Nat) (h : p.test ρ B = true) : ∃ t : TraceProof, infer t = some p.form :=
  p.derive ρ closed ((p.search_iff ρ).mp ⟨B,h⟩)

#print axioms Plan.derive
#print axioms Plan.derive_test
