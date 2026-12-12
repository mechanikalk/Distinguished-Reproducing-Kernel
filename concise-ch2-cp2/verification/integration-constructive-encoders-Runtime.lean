import Concise.ConstructiveTraceEncoder
open Drk.Logicality.NativeArithmetic
namespace EncRuntime
abbrev C := Concise.ConstructiveEncoders.encodeTraceProof
abbrev L := Concise.ConstructiveEncoders.encodeTraceChildren
private def base0 : TraceProof := .base (.eq (.refl (.lit 0)))
private def eq0 : NFormula := .equal (.lit 0) (.lit 0)
private def row : NFormula := .existsReg 3 (.conj (.equal (.ref 2) (.plus (.lit 4) (.ref 7)))
  (.neg (.disj eq0 (.equal (.lit 9) (.ref 6)))))
private def probes : List (String × Bool) :=
  let rich : List TraceProof := [
    .base (.eq (.addComm (.ref 4) (.plus (.lit 2) (.ref 8)))),
    .closedNotLess 17 (.plus (.lit 2) (.ref 7)) (.lit 1),
    .conj base0 (.closedNotLess 4 (.lit 0) (.lit 3)),
    .disjLeft base0 row,
    .disjRight row (.closedNotLess 8 (.ref 1) (.lit 7)),
    .existsIntro 5 11 row (.disjRight eq0 base0),
    .bounded 2 2 (.ref 17) row [base0, .existsIntro 9 12 row base0],
    .bounded 3 8 (.lit 12) row [],
    .bounded 1 7 (.lit 0) row [.bounded 4 6 (.lit 1) row [base0,base0]]]
  [ ("base-tag-zero", C base0 == 0),
    ("closed-tag-one", C (.closedNotLess 0 (.lit 0) (.lit 0)) == 1),
    ("conj-tag-two", C (.conj base0 base0) == 2),
    ("left-tag-three", C (.disjLeft base0 eq0) == 3),
    ("right-tag-four", C (.disjRight eq0 base0) == 4),
    ("exists-tag-five", C (.existsIntro 0 0 eq0 base0) == 5),
    ("bounded-tag-six", C (.bounded 0 0 (.lit 0) eq0 []) == 6),
    ("list-empty", L [] == 0),
    ("list-singleton", L [base0] == 1),
    ("list-double", L [base0,base0] == 2),
    ("all-rich-tree-codes", rich.all fun p => C p == encodeTraceProof p),
    ("rich-list-code", L (rich.take 3) == encodeTraceChildren (rich.take 3)),
    ("all-list-prefixes", (List.range 4).all fun n =>
      L (rich.take n) == encodeTraceChildren (rich.take n)),
    ("closed-full-payload", C (.closedNotLess 17 (.ref 23) (.lit 31)) ==
      7 * Nat.pair 17 (encodeEquation (.ref 23,.lit 31)) + 1),
    ("exists-full-payload", C (.existsIntro 13 29 row base0) ==
      7 * Nat.pair 13 (Nat.pair 29 (Nat.pair (encodeNFormula row) (C base0))) + 5),
    ("bounded-full-payload-invalid-syntax", C (.bounded 11 11 (.ref 23) row [base0]) ==
      7 * Nat.pair 11 (Nat.pair 11 (Nat.pair (encodeATerm (.ref 23))
        (Nat.pair (encodeNFormula row) (L [base0])))) + 6),
    ("reordered-list", L (rich.take 3).reverse == encodeTraceChildren (rich.take 3).reverse),
    ("repeated-list", L (List.replicate 20 base0) == encodeTraceChildren (List.replicate 20 base0)) ]
end EncRuntime

def main : IO Unit := do
  let mut count := 0
  for (label,passed) in EncRuntime.probes do
    unless passed do throw (IO.userError s!"FAILED: {label}")
    IO.println s!"PASS: {label}"
    count := count + 1
  IO.println s!"{count} runtime probes passed"
