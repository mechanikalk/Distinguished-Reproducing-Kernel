"""Check the December 17 comparison independently of the later matrix applications."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "directional"))
import replay as prior
from replay import NS, BASE, JOINT, pivot, require

SOURCE = ROOT / "checkpoint/RHMotionComparison.lean"
OUT = ROOT / ".build/motion-comparison"
SAVED = ROOT / "verification/motion-comparison"
NAMES = ["recover_december_tests", "december_same_tables", "recognition_without_evaluation"]
GROUPS = NAMES + ["directional_motion"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_source():
    raw = SOURCE.read_bytes()
    proof = raw.decode()
    require(re.findall(r"^theorem (\w+)", proof, re.M) == NAMES ==
            re.findall(r"^#print axioms (\w+)", proof, re.M), "Missing statement or axiom report")
    require(not re.search(r"\b(def|abbrev|structure|inductive|axiom|unsafe|sorry|admit|opaque|Classical|propext)\b",
                          proof), "New definition or unsupported step")
    old = (ROOT / "recovery/RHRecoveryTests.lean").read_bytes()
    require(digest(old) == "5fb65818b39f5dc1d139cccb5b7a1684d80d12dd7430c9c42e47ac70cccbef21",
            "December 17 source changed")
    tests = old.decode().split("theorem recovery_tests :", 1)[1].split(" ↔\n", 1)[1].split(" := by", 1)[0]
    require(proof.count(tests) == 2, "Changed the historical tests")
    return digest(raw)


def replay():
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHMotionComparison\n")
    driver = driver.replace(pivot.TARGET, NS + NAMES[0]).replace("selected_inverse", NAMES[0])
    require(NAMES[0] + "]?" in driver, "Missing corruption test")
    used = [path for path in prior.HISTORICAL + prior.SOURCES
            if path.name not in {"RHTracePivot.lean", "RHViewsBoundary.lean"}]
    review = json.loads((ROOT / "verification/opposed/totals.json").read_text())["files"]
    review["checkpoint/RHBeforeSelection.lean"] = "fc928e4ad49d81d4dfbb63a83b268210970cb4501c2eeb7903d1d60d4b17aaab"
    for folder in ("profiles", "directional"):
        hashes = json.loads((ROOT / "verification" / folder / "totals.json").read_text())["source_sha256"]
        review.update({folder + "/" + name: d for name, d in hashes.items()})
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            for path in used:
                require(base.digest(path) == review[str(path.relative_to(ROOT))], "Changed " + path.name)
            for path in [*used, SOURCE]:
                Path(path.name).write_bytes(path.read_bytes())
            Path("History.lean").write_text(driver)
            roots = [NS + n for n in GROUPS] + [JOINT + "hs_member_write"]
            Path("roots").write_text("\n".join(roots))
            Path("groups").write_text("\n".join(n + " " + NS + n for n in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in [*used, SOURCE]]
            for args in [*jobs, ["History.lean"]]:
                require(base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", *args]) == 0,
                        "Failed " + args[-1])
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def validate(raw):
    rows, records, groups, extra, count = json.loads(raw)
    data, bind = {r[0]: r for r in rows}, {r[0]: r for r in records}
    require(count == len(records) == len(bind) and len(rows) == len(data), "Duplicate record")
    require({n for n in data if data[n][1] == "theorem"} == bind.keys(), "Missing proof")
    baseline = gzip.decompress((prior.SAVED / "kernel.json.gz").read_bytes())
    require(digest(baseline) == "e14c049ded5bface66f56e15fbb3f4954640c1abfad764029c7cd49632317922",
            "Changed directional ledger")
    old, args, *_ = json.loads(baseline)
    historical, params = {r[0]: r for r in old}, {r[0]: r for r in args}
    added = {NS + n for n in NAMES}
    require((data.keys() - historical.keys()) == added <= bind.keys(), "Unexpected declarations")
    for n in data.keys() - added:
        require(data[n] == historical[n] and bind.get(n) == params.get(n), "Changed dependency " + n)
    require(bind[NS + NAMES[0]][1] == params[NS + "directional_select"][1] ==
            bind[NS + "directional_motion"][1], "Selection, motion and recovery inputs differ")
    require([g[0] for g in groups] == GROUPS, "Missing isolated replay")
    evidence = {}
    for label, size, proofs, rec in groups:
        seen, todo = set(), [NS + label]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][3])
        require(len(seen) == size and len(seen & bind.keys()) == proofs, "Changed dependency count")
        if label in [NAMES[0], "directional_motion"]:
            excluded = {"rax_solution", "hs_member", "hs_member_rule", "recovery_tests",
                        "before_selection_iff", "directional_iff", "directional_select", "directional_recover"}
            require(not {n.split(".")[-1] for n in seen} & excluded, "Forward proof uses solution or converse")
            require({NS + n for n in ("directional_forward", "before_selection_at")} <= seen,
                    "Missing forward derivation")
        evidence[label] = dict(declarations=size, theorems=proofs, extra_recursors=rec)
    result = dict(source_sha256=check_source(), kernel_sha256=digest(raw), declarations=len(data),
                  recorded_statements=count, extra_recursors=extra, groups=evidence,
                  new_statements=[dict(name=n, statement=data[NS+n][2], parameters=bind[NS+n][1],
                                       uses=data[NS+n][3]) for n in NAMES])
    return (json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true")
    parser.add_argument("--compare", action="store_true")
    opts = parser.parse_args()
    source = check_source()
    if opts.inventory or opts.compare:
        raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
        if opts.compare:
            require(raw == gzip.decompress((OUT / "kernel.json.gz").read_bytes()), "Fresh replay differs")
        require(validate(raw) == (SAVED / "inventory.json").read_bytes(), "Stale inventory")
    else:
        raw = replay()
        require(source == check_source(), "Source changed during replay")
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
        (OUT / "inventory.json").write_bytes(validate(raw))
    print("Checked December 17 equivalence, independent recovery and the four-point separation.")
