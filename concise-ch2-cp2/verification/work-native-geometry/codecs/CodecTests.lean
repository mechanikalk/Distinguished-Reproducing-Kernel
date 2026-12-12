import NativeGeometryCodecs
open Concise.NativeGeometryCore Concise.NativeGeometryCodecs
set_option maxRecDepth 100000

def mixedTerm : Term := .conj (.inv (.add (.neg (.var 17)) (.mul .zero .one)))
def mixedFormula : Formula := .all 23 (.imp (.conj (.nonzero mixedTerm) (.nonzero .one))
  (.conj (.eq mixedTerm mixedTerm) (.all 1 (.eq (.var 1) (.var 1)))))

def runChecks : IO Unit := do
  let tests : List (String × Bool) := [
    ("term-roundtrip-all-constructors", decide (decodeTerm (encodeTerm mixedTerm) = some mixedTerm)),
    ("formula-roundtrip-all-constructors", decide (decodeFormula (encodeFormula mixedFormula) = some mixedFormula)),
    ("proof-roundtrip-full-formula", decide (decodeProof (encodeProof (.normalize mixedFormula)) = some (Proof.normalize mixedFormula))),
    ("guarded-inverse-actual-numeric-check", checkCode (encodeProof (.normalize guardedInverse)) (encodeFormula guardedInverse)),
    ("empty-term-rejected", decide (decodeTerm 0 = none)),
    ("empty-formula-rejected", decide (decodeFormula 0 = none)),
    ("empty-proof-rejected", decide (decodeProof 0 = none)),
    ("zero-digit-malformation-rejected", decide (unpack 16 = none)),
    ("trailing-formula-garbage-rejected", decide (decodeFormula (pack (formulaTokens mixedFormula ++ [1])) = none)),
    ("trailing-term-garbage-rejected", decide (decodeTerm (pack (termTokens mixedTerm ++ [1])) = none)),
    ("wrong-proof-tag-rejected", decide (decodeProof (pack (1 :: formulaTokens guardedInverse)) = none)),
    ("wrong-claimed-formula-rejected", !(checkCode (encodeProof (.normalize guardedInverse)) (encodeFormula (.eq .zero .one)))),
    ("unguarded-inverse-rejected", !(checkCode (encodeProof (.normalize (.eq (.mul (.var 0) (.inv (.var 0))) .one)))
      (encodeFormula (.eq (.mul (.var 0) (.inv (.var 0))) .one)))),
    ("capture-rejected", !(checkCode (encodeProof (.normalize (.imp (.nonzero (.var 0))
      (.all 0 (.eq (.mul (.var 0) (.inv (.var 0))) .one)))))
      (encodeFormula (.imp (.nonzero (.var 0)) (.all 0 (.eq (.mul (.var 0) (.inv (.var 0))) .one))))))]
  for (name, ok) in tests do
    unless ok do throw (IO.userError ("Failed raw codec test: " ++ name))
    IO.println ("PASS " ++ name)
  IO.println ("Passed " ++ toString tests.length ++ " raw-code execution checks")

#eval runChecks
