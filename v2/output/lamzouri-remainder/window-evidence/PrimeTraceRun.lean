import PrimeTraceDecision

open CompactDualSpectrum

/-- The default reports an unresolved result explicitly. Opt into a
potentially exhaustive search only with --exhaustive. -/
def main (args : List String) : IO UInt32 := do
  let exhaustive := args.head? == some "--exhaustive"
  let inputs := if exhaustive then args.drop 1 else args
  if inputs.isEmpty then
    IO.eprintln "Supply one or more decimal integers after the optional --exhaustive flag."
    return 2
  for arg in inputs do
    let some z := arg.toInt? | do
      IO.eprintln s!"Invalid decimal integer {arg}"
      return 2
    if z < 2 then
      IO.println s!"{z} neither"
    else
      let n := z.toNat
      match traceCombined n with
      | some true => IO.println s!"{n} prime"
      | some false => IO.println s!"{n} composite"
      | none =>
        if exhaustive then
          let answer := if traceRecursivePrime n then "prime" else "composite"
          IO.println s!"{n} {answer} (full recursive search)"
        else
          IO.println s!"{n} unresolved"
  return 0
