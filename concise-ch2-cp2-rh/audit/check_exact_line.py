"""Replay selection with either the closed return theorem or the line test."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "polarization"))
from replay_polarization import BASE, HISTORICAL, JOINT, NS, SOURCES, pivot, require

SAVED = ROOT / "verification/exact-line"
PATCH = ROOT / "audit/direct-cycle.patch"
SHEAR = ("RHShearDiagonal.lean", "RHShearCycle.lean")
LINE = ROOT / "RHExactLine.lean"
TARGET = NS + "exact_line"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def inputs():
    files = {p.stem: p for p in (*HISTORICAL, *SOURCES)}
    stack, used = ["RHPolarSelection"], set()
    while stack:
        name = stack.pop()
        if name in files and name not in used:
            used.add(name)
            stack.extend(re.findall(r"^import (\w+)$", files[name].read_text(), re.M))
    return [*(ROOT / f for f in SHEAR), *(p for k, p in files.items() if k in used), LINE]


def replay(files, target=TARGET):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Check compiler and budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(pivot.AUDIT) == pivot.AUDIT_SHA, "Unexpected replay driver")
    name = target.split(".")[-1]
    driver = pivot.AUDIT.read_text().replace("import Response\nimport Model", "import " + files[-1].stem)
    driver = driver.replace(".hs_response_exists]?", f".RH.{name}]?").replace(
        "Corrupted existence proof", f"Corrupted {name} proof").replace(
        "Missing constructed solution", f"Missing {name}")
    require(target + "]?" in driver, "Missing corruption target")
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for file in files:
            shutil.copyfile(file, stage / file.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(PATCH)], cwd=stage, check=True)
        (stage / "CheckLine.lean").write_text(driver)
        (stage / "roots").write_text(target + "\n" + JOINT + "hs_member_write")
        suffix = "main " if target == TARGET else "model " + NS + "polar_closed\nreturn "
        (stage / "groups").write_text("selection " + NS + "polar_select\n" + suffix + target)
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for file in [*files, Path("CheckLine.lean")]:
                args = [*base.FLAGS, "-R", ".", "-o", file.stem + ".olean", file.name]
                require(base.guard.main(str(base.LEAN), args) == 0, "Failed " + file.name)
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inspect(raw):
    prior = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    require(sha(prior) == "ffb396dd6d7d54cd82330c4474e9a18c36659eaff0de38e97d8414698dfdb398", "Changed baseline")
    old, before, *_ = json.loads(prior)
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    original = {r[0]: r for r in old}
    args = {r[0]: r for r in records}
    prior_args = {r[0]: r for r in before}
    require(len(data) == len(rows) and data.keys() <= original.keys(), "Unexpected declaration")
    require(len(args) == count == len(records) and
            args.keys() == {n for n, kind, *_ in rows if kind == "theorem"}, "Missing theorem")
    require(all(r == prior_args[n] for n, r in args.items()), "Changed binder or conclusion")
    require(args[TARGET][1] == args[NS + "polar_select"][1], "Changed input")
    changed = {n for n, r in data.items() if r != original[n]}
    require(changed == {NS + "shear_cycle", NS + "shear_point_cycle"}, "Unexpected proof changes")
    for n in changed:
        require(data[n][:3] == original[n][:3] and data[n][4] == original[n][4]
                and NS + "early_cycle" in data[n][3], "Changed cycle statement")
    for n in data:
        require(n.split(".")[0] not in {"Nat", "Add", "HAdd", "OfNat", "Mathlib", "Classical"}
                and n.rsplit(".", 1)[-1] not in {"early_alternatives", "UnitStage", "DistinctAxis"},
                "Unexpected dependency " + n)
    for name, key in (("selection", "polar_select"), ("main", "exact_line")):
        todo, seen = [NS + key], set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][3])
        require([name, len(seen), len(seen & args.keys()), generated] in groups, "Bad scope " + name)
        if name == "main":
            require(seen == data.keys(), "Unused declarations")
    print(f"Checked {count} theorem statements. No natural-number dependencies in either proof.")


if __name__ == "__main__":
    require(set(sys.argv[1:]) <= {"--replay", "--return"}, "Use [--return] [--replay]")
    files = inputs()
    hashes = {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [PATCH, *files]}
    require(hashes == json.loads((SAVED / "direct-sources.json").read_text()), "Changed sources")
    saved = gzip.decompress((SAVED / "direct-kernel.json.gz").read_bytes())
    require(sha(saved) == "21d87ae463259ef05885f438628e6138c5a20e408e5d0d79900897e3076f19a7", "Changed replay")
    inspect(saved)
    target = TARGET
    if "--return" in sys.argv:
        target = NS + "exact_return"
        files[-1] = ROOT / "ExactReturn.lean"
        require(sha(files[-1].read_bytes()) == "cd4997562cabd127fdc7a33021ffcaca62eb7cda0df64fc98687e4e2fdc0e4f4", "Changed return source")
        direct = json.loads(saved)[0]
        saved = gzip.decompress((SAVED / "return-kernel.json.gz").read_bytes())
        require(sha(saved) == "5b926d156c1410ff1b092b3cc8935b46d91675d31b3c1b9060089e8a4069d406", "Changed return replay")
        rows, records, groups, _, count = json.loads(saved)
        data = {r[0]: r for r in rows}
        args = {r[0]: r[1] for r in records}
        require(args[target] == [] and len(args) == count == len(records), "Check closed theorem")
        require(set(args) == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem")
        require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                    and not r[0].startswith("Mathlib.") for r in rows), "Unexpected dependency")
        require({NS + "polar_select", NS + "polar_recover", NS + "polar_closed",
                 JOINT + "hs_member_read"} <= set(data[target][3]), "Missing return step")
        common = [r for r in direct if r[0] in data]
        require(len(common) == groups[0][1] and all(data[r[0]] == r for r in common),
                "Changed selection proof")
        print(f"Closed return checked with {count} theorem statements. The model uses Nat.")
    if "--replay" in sys.argv:
        fresh = replay(files, target)
        require(fresh == saved, "Replay differs from saved evidence")
        print("Fresh replay matches the saved ledger.")
