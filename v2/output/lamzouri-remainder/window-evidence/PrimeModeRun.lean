import PrimeModeDecision

open CompactDualSpectrum

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Supply at least one decimal integer."
    return 2
  for arg in args do
    let some z := arg.toInt? | do
      IO.eprintln s!"Invalid decimal integer {arg}"
      return 2
    if z < 2 then
      IO.println s!"{z} neither"
    else
      let n := z.toNat
      let (result, path) := match modeAttempt n with
        | some b => (b, if (cubicScreen n 3).isSome then "cubic" else "Kummer")
        | none => (gaussianPrime n, "fallback")
      let status := if result then "prime" else "composite"
      IO.println s!"{n} {status} ({path})"
  return 0
