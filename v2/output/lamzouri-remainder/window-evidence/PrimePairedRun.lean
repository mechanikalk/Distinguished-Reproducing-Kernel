import PrimePaired

/-! Command-line entry point. Only the verified Boolean algorithms decide inputs. -/

open CompactDualSpectrum

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Supply at least one decimal integer."
    return 2
  for arg in args do
    let some z := arg.toInt? | do
      IO.eprintln s!"Invalid decimal integer {arg}"
      return 2
    let result := if pairedPrimeInt z then "prime" else if z < 2 then "neither" else "composite"
    IO.println s!"{z} {result}"
  return 0
