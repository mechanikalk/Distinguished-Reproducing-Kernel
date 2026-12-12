import NativeUniquePairCodecs
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace NativeUniquePairCodecsTests
open Concise.NativeGeometryCore Concise.NativeUniquePairCore
open Concise.NativeUniquePairCodecs
open Concise.NativeGeometryCodecs

def simpleProblem : Problem :=
  ⟨[], 0, 1, [], [], [(.var 0, .zero), (.var 1, .one)]⟩
def simpleCertificate : Certificate :=
  ⟨.zero, .one, [[], []], [.one, .zero], [.zero, .one]⟩

def largeProblem : Problem :=
  ⟨[0, 17, 37], 101, 102,
    [.var 37, .zero, .one, .neg (.var 17), .add .one (.var 0),
      .mul (.var 37) .one, .inv (.var 17), .conj (.var 37)],
    [(.conj (.var 17), .add (.var 0) (.neg .one)),
      (.mul (.inv (.var 37)) (.var 37), .one)],
    [(.var 101, .zero), (.var 102, .var 37)]⟩
def largeCertificate : Certificate :=
  ⟨.conj (.inv (.var 37)), .mul (.var 17) (.neg .one),
    [[], [.one], [.var 0, .neg .one, .conj (.var 37)]],
    [.one, .inv (.var 37)], []⟩

def checkTest (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError ("FAILED: " ++ label))
  IO.println ("PASS: " ++ label)

def problemEqual (n : Nat) (p : Problem) : Bool :=
  match decodeProblem n with
  | none => false
  | some p' => decide (problemToWire p' = problemToWire p)

def certificateEqual (n : Nat) (c : Certificate) : Bool :=
  match decodeCertificate n with
  | none => false
  | some c' => decide (certificateToWire c' = certificateToWire c)

#eval do
  let pn := encodeProblem simpleProblem
  let cn := encodeCertificate simpleCertificate
  checkTest "simple problem roundtrip" (problemEqual pn simpleProblem)
  checkTest "simple certificate roundtrip" (certificateEqual cn simpleCertificate)
  checkTest "arbitrary indices and full term grammar" (problemEqual (encodeProblem largeProblem) largeProblem)
  checkTest "nested arbitrary coefficient lists" (certificateEqual (encodeCertificate largeCertificate) largeCertificate)
  checkTest "generic core accepts small unique pair" (Concise.NativeUniquePairCore.check simpleCertificate simpleProblem)
  checkTest "numeric generic acceptance" (checkCode cn pn)
  checkTest "wrong left witness rejected" (!checkCode (encodeCertificate {simpleCertificate with leftWitness := .one}) pn)
  checkTest "missing existence row rejected" (!checkCode (encodeCertificate {simpleCertificate with existence := [[]]}) pn)
  checkTest "extra uniqueness multiplier rejected" (!checkCode (encodeCertificate {simpleCertificate with uniqueLeft := [.one, .zero, .zero]}) pn)
  checkTest "zero payload rejected" ((decodeProblem 0).isNone && (decodeCertificate 0).isNone)
  checkTest "cross tags rejected" ((decodeProblem cn).isNone && (decodeCertificate pn).isNone)
  checkTest "invalid tag rejected" ((decodeProblem (pack [14])).isNone)
  checkTest "truncated problem rejected" ((decodeProblem (pack [8, 1])).isNone)
  checkTest "truncated nested list rejected" ((decodeCertificate (pack [9, 1, 1, 0, 1])).isNone)
  checkTest "extra problem suffix rejected" ((decodeProblem (pack (problemCodec.tokens simpleProblem ++ [1]))).isNone)
  checkTest "extra certificate suffix rejected" ((decodeCertificate (pack (certificateCodec.tokens simpleCertificate ++ [0, 1]))).isNone)
  checkTest "acceptance rejects appended payload" (!checkCode (pack (certificateCodec.tokens simpleCertificate ++ [1])) pn)
  checkTest "raw malformed proof rejected" (!checkCode 0 pn)
end NativeUniquePairCodecsTests
