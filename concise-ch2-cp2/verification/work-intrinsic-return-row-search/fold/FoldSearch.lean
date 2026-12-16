import SearchExtremes

set_option autoImplicit false
set_option genInjectivity false
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTraceChecker ConstructiveSoundness

/-- Every closed supported formula has one finite test, with one
    varying register. The original numerical budget is preserved. -/
theorem scFold_compile {φ : NFormula} (hs : Supported φ) (hc : formulaRegisters φ = []) :
    ∃ j row, scFin_Row row ∧ formulaRegisters (.existsReg j row) = [] ∧
      let b := fun n => scFin_eval (Function.update (fun _ => 0) j n) row
      (∀ n m, n ≤ m → b n = true → b m = true) ∧
      (∀ n, b n = scThreshold (fun _ => 0) φ n) ∧
      (∀ n, b n = true ↔ ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p ≤ n) := by
  obtain ⟨j,row,fin,closed,read⟩ := scFin_compile hs hc
  let ρ := fun _ : Nat => 0
  let b := fun n => scFin_eval (Function.update ρ j n) row
  have eq (n : Nat) : b n = scThreshold ρ φ n :=
    scCut_bool ((read ρ n).trans (scFin_eval_iff (scFin_cut_row hs n) ρ).symm)
  refine ⟨j,row,fin,closed,?_,eq,?_⟩
  · intro n m le yes
    exact (eq m).trans (scThreshold_grows ρ φ hs le ((eq n).symm.trans yes))
  intro n
  exact ((show b n = true ↔ scThreshold ρ φ n = true from
    ⟨fun t => (eq n).symm.trans t,fun t => (eq n).trans t⟩)).trans (scThreshold_bounded ρ φ hs hc n)

/-- The original rule is exactly witness extraction on monotone finite
    tests of one free number. No unbounded inner search remains. -/
theorem scFold_single : scOne_derivation ↔
    ∀ j row, scFin_Row row → formulaRegisters (.existsReg j row) = [] →
      let b := fun n => scFin_eval (Function.update (fun _ => 0) j n) row
      (∀ n m, n ≤ m → b n = true → b m = true) →
      (¬ ¬ ∃ n, b n = true) → ∃ n, b n = true := by
  let ρ := fun _ : Nat => 0
  constructor
  · intro solve j row fin closed b _ nn
    have stable := (scClean_derivation_iff ρ).mp (fun φ s c => solve φ s c ρ)
    have test (n : Nat) := scFin_eval_iff fin (Function.update ρ j n)
    have yes : numberFormula ρ (.existsReg j row) :=
      stable _ (.existsReg j (scFin_support fin)) closed
        (fun no => nn (fun ⟨n,t⟩ => no ⟨n,(test n).mp t⟩))
    obtain ⟨n,t⟩ := yes
    exact ⟨n,(test n).mpr t⟩
  intro find
  apply scThreshold_exact.mpr
  intro φ hs hc nn
  obtain ⟨j,row,fin,closed,grows,eq,_⟩ := scFold_compile hs hc
  obtain ⟨n,t⟩ := find j row fin closed grows
    (fun no => nn (fun ⟨m,hit⟩ => no ⟨m,(eq m).trans hit⟩))
  exact ⟨n,(eq n).symm.trans t⟩

/-- The bounded universal only has to run once, at zero. Its body
    asks for one number passing a finite test. This is enough to
    recover both unrestricted historical proof-search rules. -/
theorem scFold_zero : scOne_complete ↔
    ∀ j row, scFin_Row row → formulaRegisters (.existsReg j row) = [] →
      let u := boundedAt 0 1 (.lit 0) (.existsReg j row)
      numberFormula (fun _ => 0) u → ∃ p : TraceProof, infer p = some u := by
  let ρ := fun _ : Nat => 0
  constructor
  · intro solve j row fin cl
    obtain ⟨s,c,_⟩ := scCut_wrap (.existsReg j (scFin_support fin)) cl
    exact scOne_agree.mpr solve _ s c ρ
  intro solve
  apply scOne_agree.mp
  apply scFold_single.mpr
  intro j row fin cl b _ nn
  have test (n : Nat) := scFin_eval_iff fin (Function.update ρ j n)
  have hs := Supported.existsReg j (scFin_support fin)
  obtain ⟨s,c,high⟩ := scCut_wrap hs cl
  obtain ⟨p,ok⟩ := solve j row fin cl ((high ρ).1.mpr
    (fun no => nn (fun ⟨m,t⟩ => no ⟨m,(test m).mp t⟩)))
  obtain ⟨q,hit,_⟩ := scCut_transfer s c hs cl ρ (high ρ).2 p ok
  obtain ⟨n,t⟩ := trace_sound q _ hit ρ
  exact ⟨n,(test n).mpr t⟩

#print axioms scFold_compile
#print axioms scFold_single
#print axioms scFold_zero
end Concise.ConstructiveScope
