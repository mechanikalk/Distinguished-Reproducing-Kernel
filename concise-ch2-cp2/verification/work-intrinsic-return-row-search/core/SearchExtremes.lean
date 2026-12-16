import Positive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTraceChecker ConstructiveSoundness

/-- A second copy of the same budget never excludes an accepted assignment.
    This includes occurrences under every original bounded universal. -/
theorem scCut_repeat {φ : NFormula} (hs : Supported φ) (ρ : Nat → Nat) (B : Nat) :
    numberFormula ρ (scFin_cut B φ) → numberFormula ρ (scFin_cut B (scFin_cut B φ)) := by
  induction hs generalizing ρ with
  | equal a b | notEqual a b | notLess _ a b _ _ => exact id
  | conj _ _ a b => exact fun t => ⟨a ρ t.1,b ρ t.2⟩
  | disj _ _ a b => exact Or.imp (a ρ) (b ρ)
  | existsReg i _ ih => exact fun ⟨j,g,t⟩ => ⟨j,g,g,ih _ t⟩
  | bounded i k b _ _ _ _ ih =>
    exact fun t ⟨j,g,no⟩ => t ⟨j,g,fun h => no (ih _ h)⟩

theorem scCut_bool {a b : Bool} (same : a = true ↔ b = true) : a = b := by
  cases a with
  | true => exact (same.mp rfl).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact Bool.noConfusion (same.mpr rfl)

/-- The compiled formula has one outer witness and a finite body.
    Its free registers and every finite response agree with the input.
    The bound on the new witness costs no extra step, even at zero. -/
theorem scCut_project {φ : NFormula} (hs : Supported φ) :
    ∃ j row, scFin_Row row ∧ formulaRegisters (.existsReg j row) = formulaRegisters φ ∧
      ∀ ρ, (numberFormula ρ (.existsReg j row) ↔ scReal ρ φ) ∧
        ∀ B, scThreshold ρ (.existsReg j row) B = scThreshold ρ φ B := by
  obtain ⟨l,gen⟩ := scFin_abstract hs
  obtain ⟨body,fin,sub⟩ := gen l (Nat.le_refl _)
  have ok := scFin_support fin
  have outer := Supported.existsReg l ok
  refine ⟨l,body,fin,?_,?_⟩
  · exact (formulaRegisters_substitute_clean l 0 body).symm.trans
      ((congrArg formulaRegisters (sub 0)).trans (scFin_cut_regs hs 0))
  intro ρ
  have atBound (B : Nat) :
      numberFormula (Function.update ρ l B) body ↔ numberFormula ρ (scFin_cut B φ) := by
    rw [← sub B]
    exact (formula_substitution ρ l B body).symm
  refine ⟨⟨fun ⟨n,v⟩ => ⟨n,(atBound n).mp v⟩,fun ⟨n,v⟩ => ⟨n,(atBound n).mpr v⟩⟩,?_⟩
  intro B
  apply scCut_bool
  apply (scFin_eval_iff (scFin_cut_row outer B) ρ).trans
  apply Iff.trans _ (scFin_eval_iff (scFin_cut_row hs B) ρ).symm
  constructor
  · rintro ⟨n,g,t⟩
    have le : n ≤ B := (scFin_limit ρ l n l.succ (.lit B) (Nat.succ_ne_self _)
      List.not_mem_nil List.not_mem_nil).mp g
    exact scFin_cut_mono hs le ρ ((atBound n).mp (scFin_cut_sound ok B _ t))
  intro hit
  apply scTrace_witness ρ l B B ok (Nat.le_refl _)
  rw [sub]
  exact scCut_repeat hs ρ B hit

/-- Wrapping a closed expression in one universal test through zero
    preserves all stages. At unrestricted truth the wrapper is double negation. -/
theorem scCut_wrap {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = []) :
    let u := boundedAt 0 1 (.lit 0) φ
    Supported u ∧ formulaRegisters u = [] ∧
      ∀ ρ, (numberFormula ρ u ↔ ¬ ¬ numberFormula ρ φ) ∧
        ∀ B, scThreshold ρ u B = scThreshold ρ φ B := by
  have lo : 0 ∉ termRegisters (.lit 0) := List.not_mem_nil
  have hi : 1 ∉ termRegisters (.lit 0) := List.not_mem_nil
  have ne := Nat.succ_ne_self 0
  have ok := Supported.bounded 0 1 (.lit 0) ne lo hi hs
  have wrap (ρ : Nat → Nat) (ψ : NFormula) (cl : formulaRegisters ψ = []) :
      numberFormula ρ (boundedAt 0 1 (.lit 0) ψ) ↔ ¬ ¬ numberFormula ρ ψ := by
    have independent (j : Nat) :
        numberFormula ρ ψ ↔ numberFormula (Function.update ρ 0 j) ψ := by
      have h := formula_substitution ρ 0 j ψ
      rw [scClean_fresh _ _ _ (by rw [cl]; exact List.not_mem_nil)] at h
      exact h
    apply (scFin_bound ρ 0 1 (.lit 0) ψ ne lo hi).trans
    exact ⟨fun t no => t 0 (Nat.le_refl _) (fun u => no ((independent 0).mpr u)),
      fun t j _ no => t (fun u => no ((independent j).mp u))⟩
  refine ⟨ok,?_,fun ρ => ⟨wrap ρ φ hc,fun B => ?_⟩⟩
  · rw [scClean_boundRegs _ ne lo hi,hc]
    rfl
  apply scCut_bool
  apply (scFin_eval_iff (scFin_cut_row ok B) ρ).trans
  have dec := scFin_eval_iff (scFin_cut_row hs B) ρ
  apply Iff.trans _ dec.symm
  exact (wrap ρ _ ((scFin_cut_regs hs B).trans hc)).trans
    ⟨scFin_decided dec,fun t no => no t⟩

/-- At every budget the two representatives are indistinguishable.
    The lower one expresses existence of an original proof. The upper
    one expresses the impossibility of excluding all such proofs. -/
theorem scCut_extremes {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = []) :
    ∃ j row u, scFin_Row row ∧ formulaRegisters (.existsReg j row) = [] ∧
      Supported u ∧ formulaRegisters u = [] ∧
      ∀ ρ, (numberFormula ρ (.existsReg j row) ↔ ∃ p : TraceProof, infer p = some φ) ∧
        (numberFormula ρ u ↔ ¬ ¬ ∃ p : TraceProof, infer p = some φ) ∧
        ∀ B, scThreshold ρ (.existsReg j row) B = scThreshold ρ φ B ∧
          scThreshold ρ u B = scThreshold ρ φ B := by
  obtain ⟨j,row,fin,free,low⟩ := scCut_project hs
  have cl := free.trans hc
  obtain ⟨ok,closed,high⟩ := scCut_wrap (.existsReg j (scFin_support fin)) cl
  refine ⟨j,row,_,fin,cl,ok,closed,?_⟩
  intro ρ
  have lower := (low ρ).1.trans (scReal_trace ρ hs hc)
  exact ⟨lower,(high ρ).1.trans
    ⟨fun nn no => nn (fun t => no (lower.mp t)),fun nn no => nn (fun t => no (lower.mpr t))⟩,
    fun B => ⟨(low ρ).2 B,((high ρ).2 B).trans ((low ρ).2 B)⟩⟩

/-- A single successful budget moves an actual proof to any formula
    with matching responses. Neither formula needs a decision of truth. -/
theorem scCut_transfer {φ ψ : NFormula} (a : Supported φ) (c : formulaRegisters φ = [])
    (b : Supported ψ) (d : formulaRegisters ψ = []) (ρ : Nat → Nat)
    (same : ∀ B, scThreshold ρ φ B = scThreshold ρ ψ B) (p : TraceProof)
    (ok : infer p = some φ) :
    ∃ q, infer q = some ψ ∧ scTrace_weight q ≤ scTrace_weight p := by
  apply (scThreshold_bounded ρ ψ b d _).mp
  rw [← same]
  exact (scThreshold_bounded ρ φ a c _).mpr ⟨p,ok,Nat.le_refl _⟩

/-- A sharp local test, with no demand about any other search profile.
    Completeness at one sentence is exactly forward preservation of
    truth to every sentence giving the same finite answers. -/
theorem scCut_local {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = [])
    (ρ : Nat → Nat) :
    (numberFormula ρ φ → ∃ p : TraceProof, infer p = some φ) ↔
    ∀ ψ, Supported ψ → formulaRegisters ψ = [] →
      (∀ B, scThreshold ρ φ B = scThreshold ρ ψ B) →
      numberFormula ρ φ → numberFormula ρ ψ := by
  constructor
  · intro solve ψ s c same t
    obtain ⟨p,ok⟩ := solve t
    obtain ⟨q,v,_⟩ := scCut_transfer hs hc s c ρ same p ok
    exact trace_sound q ψ v ρ
  intro keep t
  obtain ⟨j,row,fin,free,low⟩ := scCut_project hs
  have valid := keep _ (.existsReg j (scFin_support fin)) (free.trans hc)
    (fun B => ((low ρ).2 B).symm) t
  exact (scReal_trace ρ hs hc).mp ((low ρ).1.mp valid)

#print axioms scCut_repeat
#print axioms scCut_bool
#print axioms scCut_project
#print axioms scCut_wrap
#print axioms scCut_extremes
#print axioms scCut_transfer
#print axioms scCut_local
end Concise.ConstructiveScope
