import PrimeAKS

/-! Executable regression checks. The reference predicate is used only in this test file. -/

open CompactDualSpectrum

private def requireCheck (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  for n in [0:10001] do
    let reference := decide (Nat.Prime n)
    requireCheck (fastPrime n == reference) s!"fastPrime failed at {n}"
    if n ≤ 1024 then
      requireCheck (aksPrime n == reference) s!"aksPrime failed at {n}"
  IO.println "fastPrime matched 0..10000 and aksPrime matched 0..1024"
  for (n, r) in [(2,29), (4,101), (15,83), (341,367), (561,443),
      (65537,1237), (6000011,2213), (16016003,2423)] do
    requireCheck (aksOrder n == r && n.gcd r == 1) s!"Bad auxiliary modulus for {n}"
  IO.println "Coprime-modulus searches passed for eight even, odd, prime and composite inputs"
  for n in [341, 561, 1105, 1729, 2047, 6601, 3215031751] do
    requireCheck (aksFastPass n && !fastPrime n && !aksPrime n) s!"Pseudoprime {n}"
  requireCheck (!fastPrimeInt (-7) && fastPrimeInt 2 && fastPrimeInt 2147483647)
    "Signed input or boundary failure"
  requireCheck (!fastPrime ((2 ^ 127 - 1) ^ 2)) "Large composite passed"
  IO.println "Pseudoprime, boundary and large composite tests passed"
  requireCheck (aksCyclicTest 341 1 1 && !aksCyclicTest 341 5 1)
    "The higher modes should expose 341"
  requireCheck (!aksCyclicTest 561 7 1) "The shifted identity should expose 561"
  requireCheck (aksCyclicRun (2 ^ 127 - 1) 11 2 == (true, 252))
    "The 127-bit single-shift count should be 252"
  requireCheck (aksShifts 101 11) "A prime failed a complete shift batch"
  requireCheck (!aksShifts 341 5) "A composite passed the selected shift batch"
  IO.println "Cyclic tests passed, including one 127-bit shift and two full batches"
