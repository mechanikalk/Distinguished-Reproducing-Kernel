import TraceRoundtrip
open Drk.Logicality.NativeArithmetic
open Concise

def a : AProof := .refl (.ref 3)
def aps : List AProof := [a, .closed (.ref 0, .lit 2), .symm a,
  .trans a (.refl (.lit 9)), .plus a a, .times a a,
  .inst 3 (.plus (.ref 3) (.lit 2)) a, .addComm (.ref 1) (.lit 2)]
def φ : NFormula := .equal (.lit 0) (.lit 0)
def np : NProof := .eq (.refl (.lit 0))
def nps : List NProof := [np, .neqClosed (.ref 0) (.lit 0), .conj np np,
  .disjLeft np (.neg φ), .disjRight (.existsReg 0 φ) np,
  .existsIntro 0 3 (.equal (.ref 0) (.lit 9)) np, .allIntro 0 np]
def tp : TraceProof := .base np
def tps : List TraceProof := [tp, .closedNotLess 0 (.ref 2) (.lit 0), .conj tp tp,
  .disjLeft tp (.neg φ), .disjRight (.existsReg 0 φ) tp,
  .existsIntro 0 3 (.equal (.ref 0) (.lit 9)) tp,
  .bounded 0 0 (.lit 0) φ [tp],
  .bounded 0 1 (.lit 0) φ [],
  .bounded 0 1 (.lit 0) φ [tp,tp]]
def lists : List (List TraceProof) := [[], [tp], tps, [.conj tp tp,tp]]

def main : IO Unit := do
  for p in aps do
    match ConstructiveCodecs.decodeAProof (encodeAProof p) with
    | none => throw (IO.userError "AProof decoding rejected encoded syntax")
    | some q => unless encodeAProof p == encodeAProof q do throw (IO.userError "AProof recode mismatch")
  for p in nps do
    match ConstructiveCodecs.decodeNProof (encodeNProof p) with
    | none => throw (IO.userError "NProof decoding rejected encoded syntax")
    | some q => unless encodeNProof p == encodeNProof q do throw (IO.userError "NProof recode mismatch")
  for p in tps do
    let code := ConstructiveEncoders.encodeTraceProof p
    match ConstructiveCodecs.decodeTraceProof code with
    | none => throw (IO.userError "Trace decoding rejected encoded syntax")
    | some q => unless code == ConstructiveEncoders.encodeTraceProof q do throw (IO.userError "Trace recode mismatch")
    unless ConstructiveCodecs.checkTraceProofCode code (encodeNFormula φ) == ConstructiveTraceChecker.check p φ do
      throw (IO.userError "Boolean encoded check mismatch")
  for ps in lists do
    let code := ConstructiveEncoders.encodeTraceChildren ps
    match ConstructiveCodecs.decodeTraceChildren code with
    | none => throw (IO.userError "Child-list decoding rejected encoded syntax")
    | some qs => unless code == ConstructiveEncoders.encodeTraceChildren qs do throw (IO.userError "Child-list recode mismatch")
  unless ConstructiveTraceChecker.check (.bounded 0 0 (.lit 0) φ [tp]) (boundedAt 0 0 (.lit 0) φ) == false do
    throw (IO.userError "Equal bound registers accepted")
  unless ConstructiveTraceChecker.check (.bounded 0 1 (.lit 0) φ []) (boundedAt 0 1 (.lit 0) φ) == false do
    throw (IO.userError "Missing child accepted")
  unless ConstructiveTraceChecker.check (.bounded 0 1 (.lit 0) φ [tp,tp]) (boundedAt 0 1 (.lit 0) φ) == false do
    throw (IO.userError "Extra child accepted")
  IO.println "Passed 40 checks: 8 AProof, 7 NProof, 9 Trace, 9 Boolean comparisons, 4 lists, 3 invalid bounded rejection guards"
