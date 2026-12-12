import PrimePaired

/-!
Matched Lean interpreter runs. The reference counts here are floors of
sqrt(phi(r)) * log₂ n for the fixed inputs. No timings enter the proofs.
These small primes are deliberately run through the entire cyclic stage.
-/

open CompactDualSpectrum

private def timed (n r checks : ℕ) (reduced : Bool) : IO Nat := do
  if hr : r ≠ 0 then do
    let _ : NeZero r := ⟨hr⟩
    let start ← IO.monoNanosNow
    let passed := if reduced then
        aksTrial n (min (pairedBound n r) n.sqrt) && pairedShifts n r
      else (List.range checks).all fun i ↦ aksCyclicTest n r (i + 1)
    unless passed do throw (IO.userError s!"Failed at {n} modulus {r}")
    let stop ← IO.monoNanosNow
    return stop - start
  else throw (IO.userError "Zero modulus")

private def median3 (x y z : Nat) : Nat :=
  x + y + z - min x (min y z) - max x (max y z)

def main : IO Unit := do
  for (n, r, count) in [(67, 41, 38), (101, 53, 48)] do
    let r' := minWeightOrder n
    let s := pairedCheckCount (aksBits n) r'
    let _ ← timed n r 1 false
    let a ← timed n r count false
    let d ← timed n r' s true
    let e ← timed n r' s true
    let b ← timed n r count false
    let c ← timed n r count false
    let f ← timed n r' s true
    IO.println s!"n={n} r={r} shifts={count} original_ns={[a,b,c]} median_ns={median3 a b c}"
    IO.println s!"n={n} r={r'} shifts={s} reduced_ns={[d,e,f]} median_ns={median3 d e f}"
