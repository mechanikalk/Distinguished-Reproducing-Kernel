import PrimeTraceWorst
import PrimeTraceTight
import PrimeTraceDescentWork
import PrimeTraceCases

open CompactDualSpectrum CompactDualSpectrum.GridComparison

private def traceSlow (n x k : ℕ) : ZMod n × ZMod n := Id.run do
  let mut u : ZMod n := 2
  let mut v : ZMod n := x
  for _ in [0:k] do
    let t := (x : ZMod n) * v - u
    u := v
    v := t
  return (u,v)

private def ladderTests : IO Unit := do
  let mut tests := 0
  for n in [2,3,4,7,8,9,15,17,19,77,323,407] do
    for x in ([0,1,2,3,4,5,9,14,37,77] : List ℕ) do
      for k in [0:70] do
        let out := traceLadder (x : ZMod n) k
        unless out.1 == traceSlow n x k && out.2 == (if k == 0 then 0 else 2*k.log2 + 1) do
          throw (IO.userError s!"Mismatch n={n} x={x} k={k}")
        tests := tests + 1
  IO.println s!"{tests} pairs and product counts match"

private def check (ok : Bool) (note : String) : IO Unit := do
  unless ok do throw (IO.userError note)

private def solo (n e : ℕ) (fs : List ℕ) : Bool :=
  let r := fs.prod
  let xy := traceProjection n e r
  decide (n.sqrt + 1 < r) &&
    (traceOrderCheck n xy.1 r fs || traceOrderCheck n xy.2 r fs)

def main : IO Unit := do
  ladderTests
  for n in [0:257] do
    let truth := decide n.Prime
    check (traceRecursivePrime n == truth && traceHarmonicPrime n == truth) s!"decision {n}"
    if !truth && n >= 5 then
      check (traceFirstChecks n == n+2) s!"scan {n}"
    if truth then
      check (traceVerifyProductWork traceProofSeed traceProofFactors n.log2 n ≤
        9*n.log2^4) s!"verification bound {n}"
  IO.println "257 recursive decisions and 257 combined total decisions matched Nat.Prime"
  let mut primes := 0
  let mut oldP := 0
  let mut oldC := 0
  let mut combinedP := 0
  let mut combinedC := 0
  let mut either := 0
  let mut joint := 0
  let mut recursive := 0
  let mut negative := 0
  let mut negP := 0
  let mut guarded := 0
  for n in [2:4097] do
    let truth := decide n.Prime
    let old := modeAttempt n
    let newResult := traceCombined n
    let sol := solo n (n-1) (traceSmallFactors n) || solo n (n+1) (traceSmallFactors (n+2))
    let quick := traceQuick n
    let autoResult := traceAuto n
    let signs := n % 2 == 1 && traceNegativeSeed n bR.toNat && traceNegativeSeed n xR
    check (traceSmallFactors n == (n-1).primeFactorsList.filter (· ≤ aksBits n ^ 2)) s!"split {n}"
    check (!old.isSome || old == some truth) s!"old {n}"
    check (!newResult.isSome || newResult == some truth) s!"new {n}"
    check (!old.isSome || newResult == old) s!"lost decision {n}"
    check ((!sol || quick) && (!quick || autoResult) && (!autoResult || truth)) s!"attempt {n}"
    check (traceAutoWork n ≤ 142*(aksBits (n+2))^5) s!"budget {n}"
    if signs then
      negative := negative + 1
      if truth then negP := negP + 1
      if !traceGuard n then guarded := guarded + 1
    if truth then
      primes := primes + 1
      if old.isSome then oldP := oldP + 1
      if newResult.isSome then combinedP := combinedP + 1
      if sol then either := either + 1
      if quick then joint := joint + 1
      if autoResult && n >= 5 then recursive := recursive + 1
    else
      if old.isSome then oldC := oldC + 1
      if newResult.isSome then combinedC := combinedC + 1
  IO.println s!"2..4096 primes={primes} composites={4095-primes} oldPrime={oldP} oldComposite={oldC} combinedPrime={combinedP} combinedComposite={combinedC}"
  IO.println s!"5..4096 primes={primes-2} eitherSolo={either} withJoint={joint} withRecursion={recursive}"
  IO.println s!"Odd inputs with four negative signs={negative} primes={negP} compositesRejectedByGuard={guarded}"
  for n in [5251,25651,9131401,2152111001,2158645721,2147509337,2149105433] do
    let truth := decide n.Prime
    let result := traceCombined n
    check (traceNegativeSeed n bR.toNat && traceNegativeSeed n xR) s!"signs {n}"
    check (!result.isSome || result == some truth) s!"large case {n}"
    IO.println s!"n={n} prime={truth} guard={traceGuard n} quick={traceQuick n} auto={traceAuto n} old={modeAttempt n} combined={result}"
  check (traceCombined 2149105433 == none) "expected an unresolved prime"
  check (traceAuto 2147509337) "recursive cofactor proof"
  check (jointGain 2152111001 && jointGain 2158645721) "joint-only examples"
  check (traceGuard pR && traceGuard 9131401) "echo collision"
  let z := traceSmallSplit pR
  IO.println s!"P-256 extracted product={z.1.prod} remaining bits={aksBits z.2}"
  check ((traceFast (xR : ZMod pR) ((pR-1)/3) == 2) &&
    (traceFast (bR.toNat : ZMod pR) ((pR-1)/3) == -1)) "third-frequency contrast"
  let total := traceFinalChecks (59*179)
  check (total == 10563) "exhaustive top-level scan"
  IO.println s!"n=10561=59*179 full search seed checks={total}"
  IO.println "All trace regression checks passed"
