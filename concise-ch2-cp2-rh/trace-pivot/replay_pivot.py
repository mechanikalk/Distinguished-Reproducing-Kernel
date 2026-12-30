"""Replay RHTracePivot after audit/check_axisread.py. Pass --inventory DIR to check saved results."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / ".build/base"
OUT = ROOT / ".build/trace-pivot"
SOURCE = HERE / "RHTracePivot.lean"
AUDIT = BASE / "tools/Audit.lean"
AUDIT_SHA = "e4531030c3aca5c706aa4f67e2a9bdd4a90f4d8f66a864109ed5857c9d68af24"
JOINT = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint."
NS = JOINT + "RH.TracePivot."
TARGET = NS + "selected_inverse"
HISTORY = [ROOT / "checkpoint/RHCheckpoint.lean", ROOT / "opposed/RHOpposed.lean",
           ROOT / "checkpoint/RHBeforeSelection.lean"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def declarations(proof):
    kinds = {"structure": "inductive", "theorem": "theorem", "def": "definition", "abbrev": "definition"}
    require(re.findall(r"^import (.+)$", proof, re.M) == ["RHOpposed"], "Changed imports")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|opaque|partial)\b", proof), "Forbidden declaration")
    found = {}
    for line, text in enumerate(proof.splitlines(), 1):
        m = re.match(r"^(structure|theorem|def|abbrev) ([\w'.]+)", text)
        if m:
            name = NS + m[2]
            require(name not in found, "Repeated name " + name)
            found[name] = (line, kinds[m[1]])
    require(found.get(TARGET, (None, None))[1] == "theorem", "Missing selected_inverse")
    reports = re.findall(r"^#print axioms ([\w'.]+)$", proof, re.M)
    require(Counter(NS + name for name in reports) == Counter(found.keys()), "Missing or extra axiom reports")
    return found


def driver(build):
    raw = AUDIT.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == AUDIT_SHA, "Unexpected kernel driver")
    body = raw.decode().split("namespace ModularAudit", 1)[1]
    body = body.replace(JOINT + "hs_response_exists]?", TARGET + "]?")
    body = body.replace("constructed solution", "selected_inverse").replace("existence proof", "selected_inverse proof")
    require(TARGET + "]?" in body, "Missing corruption test")
    header = (build / "AxisReadCheck.lean").read_text().split("/- This driver", 1)[0]
    require(re.fullmatch(r"(import [\w.]+\s+)+", header) is not None, "Unexpected import header")
    return header + "\nimport RHBeforeSelection\nimport RHTracePivot\nnamespace ModularAudit" + body


def replay(proof, names):
    require((BASE / "check.py").is_file(), "Run python3 -B audit/check_axisread.py first")
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER, "Unexpected compiler")
    expected = json.loads((ROOT / "verification/opposed/totals.json").read_text())["files"]
    expected["checkpoint/RHBeforeSelection.lean"] = "fc928e4ad49d81d4dfbb63a83b268210970cb4501c2eeb7903d1d60d4b17aaab"
    roots = base.BUILD / "axisread-roots"
    require(base.digest(roots) == "cb183d77ab8145e31a81257e712dc61e203106bdf78c86c6083084e3c77fefc5",
            "Unexpected original roots")
    prior = roots.read_text().splitlines()
    for path in HISTORY:
        require(base.digest(path) == expected[str(path.relative_to(ROOT))], "Changed " + path.name)
        prior.extend(JOINT + "RH." + n for n in re.findall(r"^theorem (\w+)", path.read_text(), re.M))
    for path in [ROOT / "axisread/RHAxisReadBoundary.lean", ROOT / "axisread/RHAxisReadMotion.lean",
                 ROOT / "RHIndexSum.lean", ROOT / "RHIndexProduct.lean", BASE / "Fold.lean"]:
        built = base.BUILD / path.name
        tag = json.loads(built.with_suffix(".json").read_text())
        require(path.read_bytes() == built.read_bytes() and base.digest(built.with_suffix(".olean")) == tag[1],
                "Rebuild " + path.name)
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    print("One guarded Lean worker,", base.BUDGET, "MiB limit", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            for path in HISTORY:
                Path(path.name).write_bytes(path.read_bytes())
            Path(SOURCE.name).write_bytes(proof)
            Path("TracePivotCheck.lean").write_text(driver(base.BUILD))
            Path("roots").write_text("\n".join([*prior, *names, JOINT + "hs_member_write"]))
            Path("groups").write_text("selected_inverse " + TARGET + "\nnonsingular " + NS + "nonsingular")
            jobs = [["-o", path.stem + ".olean", path.name] for path in [*HISTORY, SOURCE]]
            for args in [*jobs, ["TracePivotCheck.lean"]]:
                result = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", *args])
                require(result == 0, "Failed " + args[-1])
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inventory(raw, proof, names):
    rows, records, groups, extra, count = json.loads(raw)
    data = {n: (k, s, deps, types) for n, k, s, deps, types in rows}
    binders = {n: args for n, args, _ in records}
    require(len(data) == len(rows) and len(binders) == len(records) == count, "Wrong replay counts")
    require(binders.keys() == {n for n, (k, *_) in data.items() if k == "theorem"}, "Missing recording")
    for n, (kind, _, deps, _) in data.items():
        require(kind in {"inductive", "constructor", "recursor", "theorem", "definition"} and
                not n.startswith(("Mathlib", "Drk")) and n != "sorryAx" and data.keys() >= set(deps),
                "Invalid dependency at " + n)
    seen, todo = set(), [TARGET]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(data[n][2])
    group, matrix = groups
    require(group[:3] == ["selected_inverse", len(seen), len(seen & binders.keys())], "Wrong inverse closure")
    require({JOINT + "hs_member_rule", JOINT + "RH.axisread_criterion"} <= seen and
            JOINT + "hs_member" in data[TARGET][3], "Missing return criterion or solution membership")
    require(matrix[0] == "nonsingular", "Missing algebra replay")
    entries = []
    for name, (line, kind) in names.items():
        actual, signature, deps, _ = data[name]
        require(kind == actual, "Changed declaration " + name)
        entries.append(dict(name=name.removeprefix(NS), line=line, kind=kind, statement=signature,
                            binders=[dict(name=b, proof=p, head=h.removeprefix(JOINT))
                                     for b, p, h, _ in binders.get(name, [])],
                            dependencies=[n.removeprefix(NS) for n in deps if n in names],
                            used_by_inverse=name in seen))
    info = dict(source_sha256=hashlib.sha256(proof).hexdigest(), kernel_sha256=hashlib.sha256(raw).hexdigest(),
                declarations=len(data), generated_recursors=extra, recorded_theorems=count,
                inverse_declarations=len(seen), inverse_theorems=group[2], inverse_extra_recursors=group[3],
                algebra=matrix, source_counts=dict(Counter(entry["kind"] for entry in entries)), entries=entries)
    return (json.dumps(info, ensure_ascii=False, indent=2) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", metavar="DIR", type=Path, help="check saved files without running Lean")
    args = parser.parse_args()
    proof = SOURCE.read_bytes()
    names = declarations(proof.decode())
    if args.inventory:
        raw = gzip.decompress((args.inventory / "kernel.json.gz").read_bytes())
        require(inventory(raw, proof, names) == (args.inventory / "inventory.json").read_bytes(), "Stale inventory")
        print("Saved inventory matches the supplied replay ledger and source.")
        return
    raw = replay(proof, names)
    report = inventory(raw, proof, names)
    require(SOURCE.read_bytes() == proof, "Source changed during replay")
    OUT.mkdir(exist_ok=True)
    (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    (OUT / "inventory.json").write_bytes(report)
    print("Checked", len(names), "source declarations. Results in", OUT)


if __name__ == "__main__":
    main()
