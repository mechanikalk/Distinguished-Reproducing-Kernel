"""Compare the recorded 30 claims, 40 rules and solved assignments with Lean."""
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_entrypoint import ENTRY, LEAN, R, W, environment, read, require

PROBE = """
import NativeIncidenceCalculus
open Concise.NativeIncidenceClaims Concise.NativeClosureProof
open Concise.NativeJointConsistency
#eval do
  IO.println <| theory.map (fun (r : List Nat × Nat) => r.1 ++ [r.2])
  for b in seven do
    IO.println ((List.range 30).filter b)
    IO.println [distinctDimensions b, upperAlternative b, specializes b]
  for s in [Start.first,Start.stable,Start.reverse] do
    IO.println (premises s)
    IO.println (conclusions s)
    IO.println (generated s)
"""


def collect():
    source = (W / "NativeIncidenceClaims.lean").read_text()
    names = {int(i): n for n, i in re.findall(r"^abbrev (\w+) : Nat := (\d+)$", source, re.M)}
    semantics = {int(i): expr for i, expr in re.findall(r"^    \| (\d+) => (.*)$", source, re.M)}
    require(set(names) == set(semantics) == set(range(30)), "Claim index mismatch")
    receipt = read(W / "builds" / ENTRY.stem / "0003/result.json")
    with tempfile.TemporaryDirectory(dir=W) as tmp:
        src = Path(tmp) / "ReadCalculus.lean"
        src.write_text(PROBE)
        result = subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)],
                                cwd=R, env=environment(receipt["LEAN_PATH"]), check=True,
                                capture_output=True, text=True)
    data = iter(json.loads(line) for line in result.stdout.splitlines())
    table = next(data)
    require(len(table) == 40, "Rule count")
    rules = [dict(index=i, premises=r[:-1], conclusion=r[-1]) for i, r in enumerate(table)]
    fixed = [dict(true_claims=next(data), checks=next(data)) for _ in range(7)]
    require([v["true_claims"] for v in fixed if all(v["checks"])] == [list(range(30))],
            "Unique consistent assignment")
    proofs = {}
    for mode in ("first", "stable", "reverse"):
        start, end, proof = next(data), next(data), next(data)
        known = set(start)
        for j in proof:
            require(0 <= j < len(rules), j)
            rule = rules[j]
            require(set(rule["premises"]) <= known and rule["conclusion"] not in known, j)
            known.add(rule["conclusion"])
        require(known == set(end), mode)
        require(all(r["conclusion"] in known or not set(r["premises"]) <= known for r in rules), mode)
        proofs[mode] = dict(start=start, result=end, proof_rule_indices=proof)
    require(next(data, None) is None, "Extra output")
    return dict(context="For every dimension m, pair u and v, and binary relation P. The vector w is G u.",
                claims=[dict(index=i, name=names[i], interpretation=semantics[i]) for i in range(30)],
                rules=rules, proofs=proofs, checks=["11 or 12", "12 or 15", "25 implies 3"],
                unseeded_fixed_assignments=fixed)


if __name__ == "__main__":
    require(collect() == read(W / "claims.json"), "Inventory changed")
    print("PASS  30 interpretations, 40 implications, three derivations and seven fixed assignments")
