"""Exercise the numeric incidence archive with Lean's evaluator, including negative controls."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

A = Path(__file__).resolve().parent
R = A.parents[1]
ENTRY = "NativeClaimRecovery"
BUILD = A / "builds" / ENTRY / "0002"
LEAN = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")

CASES = """
import NativeClaimRecovery
open Concise.NativeClosureProof Concise.NativeIncidenceClaims Concise.NativeIncidenceArchive
open Concise.NativeClaimRecovery Concise.NativeGateUpdate
open Concise.NativeUniquePairCodecs.Tokens (encode decode)
open Concise.NativeGeometryCodecs (pack)

def activeSlots (b : Nat → Bool) := (List.range 32).filter b

#eval do
  IO.println s!"table {theory.length} {decode tableWire tableCode == some theory}"
  for s in [Start.first, Start.stable, Start.reverse] do
    let q := ask s
    let p := answer s
    let b := bits (conclusions s)
    IO.println s!"summary {(generated s).length} {verify tableCode q p} {verify tableCode q (encodeProof (generated s).dropLast)}"
    IO.println (activeSlots (update theory (premises s) b))
    IO.println (activeSlots (bits (saturate theory (premises s)).1.2))
  for i in List.finRange 30 do
    let q := encodeQuestion (trial i)
    let p := encodeProof (derivation i)
    let expected := ((List.range 30).filter (fun j => j != i.val), List.range 30)
    let shapes := decode questionWire q == some expected && decode proofWire p == some (derivation i)
    let wrong := encodeProof [if i.val == 3 then 1 else 0]
    let bad := verify tableCode q wrong
    let noSeed := verify tableCode (encodeQuestion ([], [i.val])) p
    IO.println s!"trial {i.val} {(derivation i).length} {shapes} {verify tableCode q p} {bad} {noSeed}"
  let q := ask .stable
  let p := answer .stable
  -- A redundant self-implication preserves this proof but changes the table.
  let altered := theory ++ [([0],0)]
  IO.println [raw altered q p, verify (encode tableWire altered) q p, verify tableCode q (encodeProof [theory.length])]
  IO.println [raw theory p q, raw theory p p, raw theory q q, verify q tableCode p, verify tableCode p q]
  IO.println [verify (pack [14]) q p, verify tableCode (pack [12]) p, verify tableCode q (pack [13])]
  IO.println [verify (pack (tableWire.tokens theory ++ [0])) q p,
              verify tableCode (pack (questionWire.tokens (question .stable) ++ [0])) p,
              verify tableCode q (pack (proofWire.tokens (generated .stable) ++ [0]))]
  IO.println (verify tableCode (encodeQuestion ([], [])) (encodeProof []))
  IO.println (saturate theory []).1.2
  for b in [emptyBits, smallBits, fullBits] do
    IO.println (activeSlots (update theory [] b))
"""


def expected_lines():
    full = list(range(30))
    first = [0, 1, *range(3, 17), 24, 25, 26]
    yield "table 40 true"
    for length, slots in [(17, first), (27, full), (28, full)]:
        yield f"summary {length} true false"
        yield str(slots)
        yield str(slots)
    for i in full:
        yield f"trial {i} 1 true true false false"
    yield "[true, false, false]"
    yield "[false, false, false, false, false]"
    yield "[false, false, false]"
    yield "[false, false, false]"
    yield "true"
    yield "[]"
    yield "[]"
    yield "[7, 9, 10]"
    yield str(full)


def main():
    receipt = json.loads((BUILD / "result.json").read_text())
    if receipt["status"] != "passed" or not receipt["inputs_unchanged"]:
        raise ValueError("NativeClaimRecovery 0002 was not a successful strict build")
    for suffix, field in [(".lean", "source_sha256"), (".olean", "artifact_sha256")]:
        path = A / (ENTRY + suffix)
        if hashlib.sha256(path.read_bytes()).hexdigest() != receipt[field]:
            raise ValueError(f"Current {path.name} differs from NativeClaimRecovery 0002")
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env.update(LEAN_PATH=receipt["LEAN_PATH"], LEAN_SYSROOT=str(LEAN.parents[1]))
    with tempfile.TemporaryDirectory(prefix="archive-replay-", dir=A) as tmp:
        src = Path(tmp) / "CheckIncidenceCodes.lean"
        src.write_text(CASES)
        run = subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)],
                             cwd=R, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=120)
    if run.returncode:
        raise RuntimeError(run.stdout)
    expected, actual = list(expected_lines()), run.stdout.splitlines()
    if len(actual) != len(expected):
        raise ValueError(f"Expected {len(expected)} output lines, got {len(actual)}\n{run.stdout}")
    for n, (wanted, got) in enumerate(zip(expected, actual), start=1):
        if wanted != got:
            raise ValueError(f"Output line {n} expected {wanted!r}, got {got!r}")
    print("PASS  30 single-claim recoveries, 3 closure summaries, fixed updates, "
          "tampering, tag, table and seed-free controls")


if __name__ == "__main__":
    main()
