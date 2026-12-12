import PrimePeriodCompute

/-!
# Reciprocal-period regression tests

Recompute the full cyclic coefficient vector by multiplying the trinomial
one step at a time over natural remainders. This uses neither folding nor
binary powering. A separate comparison checks the convolution counter.
-/

open CompactDualSpectrum

private def direct (n d a : ℕ) : Bool := Id.run do
  let r := 2*d + 1
  let mut v := Vector.ofFn (n := r) fun i ↦ if i.val == 0 then 1 % n else 0
  for _ in [0:n] do
    let u := v
    v := Vector.ofFn (n := r) fun i ↦
      (a * u[i] + u[(i.val + r - 1) % r]! + u[(i.val + 1) % r]!) % n
  for i in [0:r] do
    let expected := ((if i == 0 then a else 0) + (if i == n % r then 1 else 0) +
      (if i == (r - n % r) % r then 1 else 0)) % n
    if v[i]! != expected then return false
  return true

private def requireCheck (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  let inputs := (List.range 32) ++ [65, 67, 89, 91, 101, 121, 341, 561, 1105, 1729]
  let mut seen := 0
  for n in inputs do
    for d in [0, 1, 2, 3, 4, 7] do
      for a in [0, 1, 2, 6, 13] do
        let ok := periodTest n d a
        requireCheck (ok == direct n d a) s!"Cyclic coefficient mismatch at n={n} d={d} a={a}"
        seen := seen + 1
  IO.println s!"{seen} folded tests matched independent repeated trinomial multiplication"
  for (n, d, a, count) in [(0,0,0,0), (1,1,2,0), (2,1,1,1), (31,5,3,8),
      (341,7,2,12), (561,6,1,12), (2 ^ 31 - 1,7,3,60), (2 ^ 127 - 1,4,1,252)] do
    let actual := periodConvolutions n d a
    requireCheck (actual == count) s!"n={n} expected {count} convolutions, got {actual}"
  IO.println "Eight convolution-count fixtures passed, including one 127-bit exponent"
