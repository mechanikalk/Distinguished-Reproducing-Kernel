import PrimeKummerDecision

/-!
# Regression tests for the Kummer branch

Compare the packed congruence against a direct binomial expansion
with the wraparound rule X^d = 3. Large fixtures exercise both decisions
at the Euler guard and at the polynomial comparison.
-/

open CompactDualSpectrum

private def checkResult (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def directTest (n d : ℕ) : Bool := Id.run do
  let mut coeffs := Array.replicate d (0 : ℕ)
  let mut choose := 1
  -- Omit the endpoints, which cancel X^n + 1 before reduction.
  for k in [1:n] do
    choose := choose * (n + 1 - k) / k
    coeffs := coeffs.modify (k % d) fun c => c + choose * 3 ^ (k / d)
  return coeffs.all fun c => c % n == 0

private def checkLarge (n factor count : ℕ) (passEuler : Bool) : IO Unit := do
  if h : n = 0 then throw (IO.userError "Zero fixture")
  else
    let _ : NeZero n := ⟨h⟩
    let d := kummerDegree n
    let expected := factor == 0
    if expected then
      checkResult (decide n.Prime) s!"Invalid prime fixture {n}"
    else
      checkResult (1 < factor && factor < n && n % factor == 0) s!"Invalid factor of {n}"
    checkResult (1 < n && 32 ≤ aksBits n && n % 12 == 5 && d == 512 && (n - 1) % d == 0)
      s!"Ineligible fixture {n} at degree {d}"
    let euler := kummerPow n 3 ((n - 1) / 2) == n - 1
    checkResult (aksPowerFree n && euler == passEuler) s!"Unexpected guard at {n}"
    let shifted := kummerTest n d
    let calls := kummerConvolutions n d
    let result := kummerPrime n
    checkResult (shifted == expected && result == expected) s!"Wrong decision at {n}"
    checkResult (calls == count) s!"Expected {count} convolutions at {n}, got {calls}"
    IO.println s!"n={n} d={d} Euler={euler} shift={shifted} directCalls={calls} prime={result}"

def main : IO Unit := do
  for n in [0:501] do
    checkResult (kummerPrime n == decide n.Prime) s!"Decision mismatch at {n}"
  IO.println "kummerPrime matched Nat.Prime on 0 through 500"
  let mut seen := 0
  for n in [2:65] do
    if h : n ≠ 0 then
      let _ : NeZero n := ⟨h⟩
      for d in [2:13] do
        let test := kummerTest n d
        checkResult (test == directTest n d) s!"Coefficient mismatch at n={n} d={d}"
        checkResult (!decide n.Prime || test) s!"Prime rejected at n={n} d={d}"
        seen := seen + 1
  IO.println s!"{seen} packed tests matched direct binomial expansions"
  checkLarge 2147484161 0 31 true
  checkLarge 4294967297 641 32 false
  checkLarge 8321168897 706561 32 true
  checkLarge 23593907201 921601 34 true
  checkLarge 16045147649 310273 33 true
