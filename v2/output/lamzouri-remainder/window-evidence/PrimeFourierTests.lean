import PrimeTraceTree
import PrimeTraceFresh

open CompactDualSpectrum CompactDualSpectrum.GridComparison

private def check (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError label)

/-- Independent comparison against Nat.Prime. Explicit factor lists
are used only to test the supplied-data interface. -/
def main : IO Unit := do
  let mut fresh := 0
  for n in [5:257] do
    if decide n.Prime then
      for r in [1:n.sqrt+1] do
        let a := traceFresh n r
        let expect := (List.range n).find? (fun (j : ℕ) => decide (j > 0) && (j : ZMod n)^r != 1)
        check (a.isSome && a == expect) s!"fresh mode n={n} r={r}"
        fresh := fresh + 1
  IO.println s!"{fresh} first escaping seeds matched direct powers"
  (← IO.getStdout).flush
  let mut maxProbe := 0
  let mut maxScan := 0
  let mut prime := 0
  let mut composite := 0
  let mut primeMiss := 0
  let mut compositeMiss := 0
  for n in [0:4097] do
    let ref := decide n.Prime
    let result := traceFourier n
    check (result.2 ≤ 800000 * aksBits n ^ 5) s!"tree budget n={n}"
    if result.1.isSome then
      check (result.1 == some ref) s!"tree decision n={n}"
      if n >= 2 then
        if ref then prime := prime + 1 else composite := composite + 1
    else
      if ref then primeMiss := primeMiss + 1 else compositeMiss := compositeMiss + 1
    if n >= 5 then
      let fs := (n-1).primeFactorsList
      let data := traceDiscovery n fs
      check (data.accepts == ref) s!"joint period n={n}"
      check (data.probes ≤ traceSeedLimit n && data.scans ≤ n.log2) s!"caps n={n}"
      let work := (data.probes + 3 * fs.length * data.scans) * (2*n.log2+1) * aksBits n ^ 2
      check (work ≤ 8198 * aksBits n ^ 5) s!"sweep budget n={n}"
      maxProbe := max maxProbe data.probes
      maxScan := max maxScan data.scans
  IO.println s!"Automatic 2..4096 primes={prime} composites={composite} unresolvedPrimes={primeMiss} unresolvedComposites={compositeMiss}"
  IO.println s!"Supplied factors 5..4096 all 4092 decisions correct. Max probes={maxProbe}, max scans={maxScan}"
  (← IO.getStdout).flush
  for n in [233687,254699,636407,2149105433,2147509337,2152111001,2158645721,
      9131401,10561,traceThirdComposite] do
    let result := traceFourier n
    let s := traceSmallSplit n
    let split := traceModeSplit n s.2
    let truth := if n == traceThirdComposite then false else decide n.Prime
    check (!result.1.isSome || result.1 == some truth) s!"large decision n={n}"
    check (result.2 ≤ 800000 * aksBits n ^ 5) s!"large budget n={n}"
    IO.println s!"n={n} truth={truth} residue={s.2} split={split} decision={result.1} work={result.2}"
  check ((traceFourier 254699).1 == none) "expected gap"
  check ((traceFourier 2149105433).1 == some true) "earlier gap"
  check (traceDiscover 254699 [2,347,367]) "supplied factor repair"
  let z := traceThirdResponse traceThirdComposite 2
  check ((z-2).val.gcd traceThirdComposite == 7111099 &&
    (z+1).val.gcd traceThirdComposite == 28444393) "third factors"
  (← IO.getStdout).flush
  let supplied := traceDiscovery pR traceFactorsB
  check supplied.accepts "P-256 supplied factors"
  IO.println s!"P-256 supplied factors probes={supplied.probes} scans={supplied.scans}"
  (← IO.getStdout).flush
  let full := traceFourier pR
  check (!full.1.isSome || full.1 == some true) "P-256 automatic decision"
  IO.println s!"P-256 automatic result={full.1} work={full.2}"
  IO.println "All Fourier discovery regression checks passed"
