import PrimeTraceTree

open CompactDualSpectrum

/-- Bounded test only. No exhaustive or randomized fallback. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Supply at least one integer in decimal."
    return 2
  for arg in args do
    let some z := arg.toInt? | do
      IO.eprintln s!"Invalid decimal integer {arg}"
      return 2
    if z < 2 then
      IO.println s!"{z} neither"
    else
      let n := z.toNat
      let w := traceFourier n
      let verdict := match w.1 with
        | some true => "prime"
        | some false => "composite"
        | none => "unresolved"
      IO.println s!"{n} {verdict} (model charge {w.2})"
  return 0
