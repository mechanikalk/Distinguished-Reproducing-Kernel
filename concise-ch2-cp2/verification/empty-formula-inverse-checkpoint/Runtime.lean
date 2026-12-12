import Concise.ConstructiveFormulaRoundtrip
open Drk.Logicality.NativeArithmetic

def terms : List ATerm := [
  .lit 0, .lit 7, .ref 0, .ref 4,
  .plus (.lit 0) (.ref 0), .times (.ref 1) (.lit 2),
  .plus (.times (.ref 2) (.lit 0)) (.ref 1)]

def formulas : List NFormula := [
  .equal (.lit 0) (.lit 0),
  .equal (.ref 4) (.times (.ref 1) (.lit 2)),
  .conj (.equal (.lit 0) (.lit 0)) (.equal (.lit 0) (.lit 1)),
  .disj (.equal (.lit 0) (.lit 1)) (.equal (.ref 0) (.ref 0)),
  .neg (.equal (.lit 0) (.lit 1)),
  .existsReg 0 (.equal (.ref 0) (.lit 0)),
  .existsReg 3 (.neg (.equal (.ref 3) (.lit 1))),
  .existsReg 0 (.existsReg 0 (.equal (.ref 0) (.ref 1)))]

def main : IO Unit := do
  for t in terms do
    unless Concise.ConstructiveCodecs.decodeATerm (encodeATerm t) == some t do
      throw (IO.userError "term roundtrip failed")
  for t in terms do
    let e := (t, ATerm.ref 2)
    unless Concise.ConstructiveCodecs.decodeEquation (encodeEquation e) == some e do
      throw (IO.userError "equation roundtrip failed")
  for φ in formulas do
    unless Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula φ) == some φ do
      throw (IO.userError "formula roundtrip failed")
  for (a,b) in [(0,0),(0,1),(1,0),(1,1),(2,3),(3,2),(12,12),(100,3)] do
    unless Nat.unpair (Nat.pair a b) == (a,b) do
      throw (IO.userError "pair boundary failed")
  IO.println "Passed 30 runtime checks: 7 terms, 7 equations, 8 formulas, 8 pairing boundaries"
