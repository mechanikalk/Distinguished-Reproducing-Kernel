import PrimePaired

/-! Regression checks. Nat.Prime is used as a reference only in the tests. -/

open CompactDualSpectrum

private def requireCheck (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  for n in [0:10001] do
    requireCheck (pairedPrime n == decide (Nat.Prime n)) s!"Mismatch at {n}"
  IO.println "pairedPrime matched Nat.Prime on 0 through 10000"
  requireCheck (!pairedPrimeInt (-7) && pairedPrimeInt 2 && pairedPrimeInt 2147483647)
    "Signed or boundary case"
  for n in [341, 561, 1105, 1729, 2047, 6601, 3215031751] do
    requireCheck (aksFastPass n && !pairedPrime n) s!"Pseudoprime {n}"
  requireCheck (!pairedEarly 3215031751) "Expected an early divisor"
  requireCheck (aksFastPass 21515221081 && pairedEarly 21515221081 &&
    aksPowerFree 21515221081 && !pairedPrime 21515221081)
    "The later trial sweep should detect 1531 * 3061 * 4591"
  requireCheck (!pairedPrime ((2 ^ 127 - 1) ^ 2)) "Large perfect square"
  IO.println "Signed, pseudoprime and perfect-square checks passed"
  for (n, r, s) in [(67,41,12), (101,41,12), (341,89,21), (561,89,24),
      (65537,271,69), (100043,277,69), (6000073,509,128), (17179869209,1163,299)] do
    requireCheck (minWeightOrder n == r && pairedCheckCount (aksBits n) r == s)
      s!"Unexpected modulus or shift count for {n}"
  requireCheck (weightScanEnd 17179869209 == 1229 && weightScanEnd 101 == 53)
    "Unexpected search endpoints"
  requireCheck (pairedBound 17179869209 1163 < Nat.sqrt 17179869209)
    "Large benchmark should require a polynomial batch"
  IO.println "Eight modulus and shift-count checks passed"
  requireCheck (pairedShifts 67 41 && pairedShifts 101 41)
    "A prime failed its complete polynomial batch"
  requireCheck (!pairedShifts 341 89 && !pairedShifts 561 89)
    "A pseudoprime passed its polynomial batch"
  requireCheck (aksCyclicTest 341 1 1 && !aksCyclicTest 341 5 1)
    "Higher modes did not expose 341"
  IO.println "Forced cyclic batches and higher-mode checks passed"
