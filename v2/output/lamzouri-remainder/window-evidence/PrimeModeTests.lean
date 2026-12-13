import PrimeModeWork

open CompactDualSpectrum

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Same seed, inputs, stop conditions and tripling budget. The fourth
column also checks the untransformed iterate itself. -/
private def compareProbes (seed : ℕ) (oddOnly : Bool) : IO Unit := do
  let mut eligible := 0
  let mut orig := 0
  let mut signed := 0
  let mut extra := 0
  let mut withZero := 0
  let mut addedGcd := 0
  let mut oldGcd := 0
  for n in [2:4097] do
    if n % 3 != 0 && (!oddOnly || n % 2 == 1) && !decide n.Prime then
      eligible := eligible + 1
      let proper := fun (g : ℕ) => decide (1 < g ∧ g < n)
      let mut v : ZMod n := seed
      let mut a := false
      let mut b := false
      let mut c := false
      let mut d := false
      for _ in [0:aksBits n] do
        let g := proper (Nat.gcd n (v^2-1).val)
        let h := proper (harmonicFactor n v)
        if !a then oldGcd := oldGcd + 1
        if !c then addedGcd := addedGcd + (if h then 1 else 2)
        a := a || g
        b := b || h
        c := c || proper (screenDivisor n v)
        d := d || g || proper (Nat.gcd n v.val)
        v := cubicTrace v
      check (!a || b) s!"Lost baseline hit on {n}"
      check (!b || c) s!"Lost signed hit on {n}"
      check (c == (cubicScreen n seed == some false)) s!"Mismatch on {n}"
      if a then orig := orig + 1
      if b then signed := signed + 1
      if c then extra := extra + 1
      if d then withZero := withZero + 1
  IO.println s!"seed={seed} oddOnly={oddOnly} composites={eligible} original={orig} signed={signed} harmonic={extra} originalPlusZero={withZero} originalGcdCalls={oldGcd} harmonicGcdCalls={addedGcd}"

def main : IO Unit := do
  compareProbes 3 false
  compareProbes 4 false
  compareProbes 3 true
  compareProbes 4 true
  let mut primeHits := 0
  let mut compositeHits := 0
  let mut unresolved := 0
  for n in [0:4097] do
    let prime := decide n.Prime
    check (modePrime n == prime) s!"Incorrect decision at {n}"
    check ((kummerPowerFree n).1 == aksPowerFree n) s!"Power mismatch at {n}"
    match cubicScreen n 3 with
    | some true =>
      check prime s!"False certificate at {n}"
      primeHits := primeHits + 1
    | some false =>
      check (!prime) s!"False divisor at {n}"
      compositeHits := compositeHits + 1
    | none => unresolved := unresolved + 1
  IO.println "Verified 4097 decisions against Nat.Prime and 4097 power sweeps against aksPowerFree"
  IO.println s!"Cubic seed 3 alone certified {primeHits} primes and rejected {compositeHits} composites"
  IO.println s!"{unresolved} inputs required the fallback"
  for n in [19, 437, 77, 403, 41, 323] do
    IO.println s!"n={n} cubicScreen={cubicScreen n 3} modePrime={modePrime n}"
  for (n, answer) in [(2147484161, true), (4294967297, false), (8321168897, false),
      (23593907201, false), (16045147649, false)] do
    let hit := modeAttempt n
    check (hit == some answer) s!"Unresolved or incorrect Kummer fixture at {n}"
    let L := aksBits n
    let d := kummerDegree n
    let fallbackBatch := periodChecks L d
    IO.println s!"n={n} L={L} d={d} cubic={cubicScreen n 3} attempt={hit} periodChecks(L,d)={fallbackBatch}"
  let mut seedCases := 0
  for p in [2:128] do
    if p != 3 && decide p.Prime then
      for k in [0:6] do
        let count := ((List.range p).filter fun x => cubicMode p x k == -1).length
        let r := 3^(k+1)
        let expected := if (p-1)%r == 0 || (p+1)%r == 0 then 3^k else 0
        check (count == expected) s!"Seed count mismatch at p={p} k={k}"
        if p != 2 then
          let count2 := ((List.range p).filter fun x => cubicMode p (secondSeed p x) k == -1).length
          check (count2 == 2 * expected) s!"Second seed count mismatch at p={p} k={k}"
        seedCases := seedCases + 1
  IO.println s!"Verified {seedCases} seed counts by exhaustive enumeration"
  for x in [0:256] do
    for y in [0:256] do
      check (kummerKara 3 x y == (x*y, kummerKaraCost 3)) s!"Product mismatch at {x}, {y}"
  IO.println "Verified 65536 Karatsuba products and counters"
