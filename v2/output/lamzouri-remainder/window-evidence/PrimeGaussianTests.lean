import PrimeGaussianDecision

open CompactDualSpectrum

private def ensure (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def main : IO Unit := do
  for n in [0:10001] do
    ensure (gaussianPrime n == decide (Nat.Prime n)) s!"Decision mismatch at {n}"
  IO.println "gaussianPrime matched Nat.Prime on 0 through 10000"
  for n in [341, 561, 1105, 1729, 2047, 6601, 3215031751, 21515221081] do
    ensure (aksFastPass n && !gaussianPrime n) s!"Unexpected pseudoprime result for {n}"
  ensure (!gaussianPrimeInt (-5) && gaussianPrimeInt 2 && gaussianPrimeInt 2147483659 &&
    gaussianPrimeInt 549755813911) "Signed input or prime decision failure"
  ensure (!gaussianCore ((2 ^ 127 - 1) ^ 2)) "The core accepted a perfect square"
  IO.println "Signed, pseudoprime, large-square and trial shortcut tests passed"
  for (n, d, k) in [(2147483659,323,202), (549755813911,509,312)] do
    ensure (gaussianChoice n == some d && periodChecks (aksBits n) d == k)
      s!"Wrong degree or shift count for {n}"
    ensure (gaussianEligible n d && !gaussianEligible n 0) s!"Bad conductor check for {n}"
  ensure (gaussianBatch 67 5 && !gaussianBatch 341 5) "Forced small Gaussian batch failure"
  ensure ((shiftScan (fun i => decide (i ≠ 19)) 1 100) == (false,19))
    "First failure count"
  ensure ((shiftScan (fun _ => true) 1 100000) == (true,100000)) "Successful prefix length"
  IO.println "Both benchmark degrees, forced small batches and early-exit counters passed"
