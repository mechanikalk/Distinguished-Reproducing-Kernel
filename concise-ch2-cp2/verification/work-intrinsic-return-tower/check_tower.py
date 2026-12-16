"""Check the single-root inventory, optionally with another fresh Lean replay."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FILES = ["ReturnCoTower.lean", "CheckTower.lean", "lean.sh", "lean_path.txt", "forbidden.txt"]
NS = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint."

def require(ok, why):
    if not ok:
        raise SystemExit(why)

def inventory(graph):
    entries = {name: (module, kind, deps) for name, module, kind, deps in graph["entries"]}
    require(len(entries) == len(graph["entries"]), "Duplicate declarations")
    def closure(root):
        pending, seen = [NS + root], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            pending.extend(entries[name][2])
        return seen
    require(graph["root"] == NS + "co_tower", "Unexpected root")
    require(closure("co_tower") == entries.keys(), "Unrelated or missing entries")
    datum = closure("co_datum")
    require(datum == set(graph["basis"]), "Wrong formal input")
    require(not any(entries[k][1] == "theorem" for k in datum), "A proof entered the input")
    require(graph["imports"] == graph["trust"] == 0, "Replay configuration")
    require(len(entries) + len(graph["extra"]) == graph["checked"], "Kernel count")
    require(sum(k == "theorem" for m,k,d in entries.values()) == graph["proofs"], "Proof count")
    require(not set(graph["owners"]).intersection((ROOT/"forbidden.txt").read_text().splitlines()), "Blocked module")
    require(not any(k in ("axiom", "quotient") for m,k,d in entries.values()), "Prohibited declaration")
    require({"Nat","Bool"}.isdisjoint(datum), "Native number or boolean in the input")
    for name in ("co_original_faces","ir_carry_operations","co_phase","co_roots","rs_solution"):
        require(NS + name in entries, "Missing " + name)
    print(f"Datum {len(datum)} declarations, zero proofs")
    print(f"Recovery {len(entries)} declarations, {graph['proofs']} proofs, {graph['checked']} kernel declarations")

def replay():
    with tempfile.TemporaryDirectory() as tmp:
        for name in FILES:
            shutil.copyfile(ROOT/name, Path(tmp)/name)
        def lean(*args):
            p = subprocess.run(["sh","lean.sh","-s","131072",*args],cwd=tmp,text=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(p.returncode == 0, p.stdout[:3000])
            return p.stdout.splitlines()
        version = lean("--version")
        log = lean("-o","ReturnCoTower.olean","ReturnCoTower.lean")
        for term in ["co_original_faces", "co_tower"]:
            require(f"'{NS}{term}' does not depend on any axioms" in log, term)
        out = lean("CheckTower.lean")
        rows = [x[6:] for x in out if x.startswith("TOWER ")]
        require(len(rows)==1 and "Corrupted proof rejected" in out, "Replay control")
        graph = json.loads(rows[0])
        report = version + log + [x for x in out if not x.startswith("TOWER ")]
        print("\n".join(report))
        return graph, "\n".join(report) + "\n"

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay",action="store_true")
    args = ap.parse_args()
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ",1)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest, name+" changed")
    with gzip.open(ROOT/"tower-graph.json.gz","rt") as f:
        graph = json.load(f)
    inventory(graph)
    if args.replay:
        checked, log = replay()
        require(graph == checked, "Different proof graph")
        require((ROOT/"tower-replay.log").read_text()==log, "Different replay report")
        print("Fresh replay matches the graph and log.")

if __name__ == "__main__":
    main()
