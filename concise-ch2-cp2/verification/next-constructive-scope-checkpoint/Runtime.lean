import ScopeLegacyBridge
open Drk.Logicality.NativeArithmetic
namespace ScopeRuntime
open Concise.ConstructiveScopeDraft in
private def probeTerms : List ATerm :=
  [.lit 0, .lit 1, .lit 2, .ref 0, .ref 1, .ref 3,
   .plus (.ref 0) (.ref 0), .times (.ref 1) (.plus (.lit 7) (.ref 3)),
   .plus (.times (.ref 0) (.ref 1)) (.times (.ref 3) (.lit 2))]

def run : IO Unit := do
  let mut termChecks := 0
  let mut formulaChecks := 0
  for a in probeTerms do
    for i in List.range 7 do
      if Concise.ConstructiveScopeDraft.member i (Concise.ConstructiveScopeDraft.termRegisters a) !=
          decide (i ∈ termRegisters a) then throw (IO.userError "term membership mismatch")
      termChecks := termChecks + 1
    if Concise.ConstructiveScopeDraft.termClosed a != decide (termRegisters a = ∅) then
      throw (IO.userError "term closedness mismatch")
  let atoms := probeTerms.flatMap fun a => probeTerms.map fun b => NFormula.equal a b
  let rows := atoms.take 8 ++
    [.existsReg 3 (.equal (.ref 3) (.lit 7)),
     .existsReg 0 (.existsReg 0 (.equal (.ref 0) (.ref 1))),
     .neg (.neg (.equal (.lit 0) (.lit 0))),
     .disj (.equal (.lit 0) (.lit 1)) (.existsReg 3 (.equal (.ref 3) (.lit 7)))]
  let bounded := (List.range 4).flatMap fun i => (List.range 4).flatMap fun k =>
    probeTerms.flatMap fun a => rows.map fun row => boundedAt i k a row
  let less := (List.range 4).flatMap fun k => probeTerms.flatMap fun a =>
    probeTerms.map fun b => NFormula.neg (lessAt k a b)
  let malformed := [
    NFormula.neg (.existsReg 0 (.equal (.plus (.plus (.lit 2) (.ref 1)) (.lit 1)) (.lit 3))),
    .neg (.existsReg 0 (.equal (.plus (.plus (.lit 2) (.ref 0)) (.lit 2)) (.lit 3))),
    .neg (.existsReg 0 (.equal (.times (.lit 2) (.ref 0)) (.lit 3))),
    .neg (.existsReg 0 (.conj (.neg (.existsReg 1 (.equal
       (.plus (.plus (.lit 2) (.ref 1)) (.lit 1)) (.ref 2))))
       (.neg (.equal (.lit 0) (.lit 0)))))]
  let formulas := atoms ++ atoms.map NFormula.neg ++ rows ++ bounded ++ less ++ malformed ++
    rows.flatMap (fun a => rows.map (NFormula.conj a)) ++
    rows.flatMap (fun a => rows.map (NFormula.disj a)) ++
    (List.range 4).flatMap (fun i => rows.map (NFormula.existsReg i))
  for φ in formulas do
    if Concise.ConstructiveScopeDraft.traceSupported φ != traceSupported φ then
      throw (IO.userError "recognized-language mismatch")
    if Concise.ConstructiveScopeDraft.formulaClosed φ != decide (formulaRegisters φ = ∅) then
      throw (IO.userError "formula closedness mismatch")
    for i in List.range 7 do
      if Concise.ConstructiveScopeDraft.member i (Concise.ConstructiveScopeDraft.formulaRegisters φ) !=
          decide (i ∈ formulaRegisters φ) then throw (IO.userError "formula membership mismatch")
    formulaChecks := formulaChecks + 1
  if Concise.ConstructiveScopeDraft.formulaRegisters
      (.existsReg 0 (.equal (.plus (.ref 0) (.ref 0)) (.ref 1))) != [1] then
    throw (IO.userError "binder must remove all duplicates")
  if Concise.ConstructiveScopeDraft.termRegisters (.plus (.ref 0) (.ref 0)) != [0,0] then
    throw (IO.userError "duplicate-preserving data changed")
  if !(Concise.ConstructiveScopeDraft.traceSupported
      (boundedAt 0 1 (.lit 2) (.existsReg 3 (.equal (.ref 3) (.lit 7))))) then
    throw (IO.userError "unbounded existential row narrowed")
  IO.println s!"PASS: {termChecks} term memberships; {formulaChecks} formulas, each recognition/closedness/7 memberships; duplicate/binder/unbounded-row probes."
end ScopeRuntime

def main : IO Unit := ScopeRuntime.run
