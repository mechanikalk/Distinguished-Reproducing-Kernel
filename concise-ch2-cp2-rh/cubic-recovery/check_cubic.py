"""Check the cubic comparison and its closed instance against the locked selection."""
import argparse
import gzip
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
from check_exact_line import NS, JOINT, require, sha

MODULES = ("Notation", "Shear", "Action", "Read", "Comparison", "Recovery")
FILES = [HERE / ("FplCubic" + name + ".lean") for name in MODULES]
ENTRY, MODEL = NS + "cubic_recovery", NS + "cubic_recovery_model"
SAVED = ROOT / "verification/cubic-recovery"


def compare_definitions(notation, comparison):
    """Compare the written formulas with the locked header and local lets."""
    anchor = (ROOT / "polarization/RHPolarSelection.lean").read_text()
    statement = anchor.split("theorem polar_select (given : ", 1)[1]
    def body(src, name):
        block = src.split("def " + name + " ", 1)[1].split(":=", 1)[1]
        return " ".join(block.split("\n\n", 1)[0].split())

    given = statement.split(") :", 1)[0]
    require(body(comparison, "cr_datum") == " ".join(given.split()), "Altered datum in conclusion")
    for name, local in (("cr_add", "add"), ("cr_mul", "mul"), ("cr_graph", "S")):
        rhs = statement.split("let " + local + " (", 1)[1].split(":=", 1)[1].split("let ", 1)[0]
        expected = " ".join(rhs.split()).replace("add ", "cr_add Q ").replace("mul ", "cr_mul Q e ")
        require(body(notation, name) == expected, "Changed cubic definition " + name)


def sources():
    lock.sources()
    compare_definitions(FILES[0].read_text(), FILES[4].read_text())
    approved = {"RHPolarSelection"}
    for p in FILES:
        lock.local_header(p.read_text(), approved)
        approved.add(p.stem)
    files = [*prior.inputs()[:-1], *FILES]
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [prior.PATCH, *files]}


def inspect(raw):
    rows, records, groups, _, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(data) == len(rows) and len(args) == len(records) == count, "Incomplete inventory")
    require(set(args) == {r[0] for r in rows if r[1] == "theorem"}, "Theorem coverage")
    require(all(r[1] in {"theorem", "definition", "constructor", "inductive", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows), "Foundation")
    lock.validate(data, args, [ENTRY])
    lock.no_new_foundation(data, [ENTRY])
    general = lock.closure(data, ENTRY)
    local = {NS + n for p in FILES for n in re.findall(r"^(?:theorem|def) (\w+)", p.read_text(), re.M)}
    require(general - lock.closure(data, lock.ANCHOR) == local - {MODEL}, "Unexpected proof dependencies")
    steps = {"polar_recover", "cr_compare", "cr_obstruction", "cr_read", "cr_carry",
             "cr_diff", "cr_bridge", "cr_sum_pull", "cr_mul_pull", "cr_add_iff", "cr_mul_iff"}
    require({NS + name for name in steps} <= general, "Missing cubic proof step")
    require({JOINT + name for name in ("rw_across", "un_cube", "un_mul")} <= general,
            "Missing contact transport")
    require([a[0] for a in args[NS + "cr_obstruction"]] == ["X", "S", "e"] and
            all(not a[1] for a in args[NS + "cr_obstruction"]), "Added graph premise")
    require(not any(n.split(".")[0] in {"Nat", "OfNat", "HAdd", "HMul", "Add", "Mul"}
                    for n in general), "External arithmetic in the general proof")
    require(NS + "polar_closed" not in general and MODEL not in general, "Witness used as input")
    require(not args[MODEL] and {ENTRY, NS + "polar_closed", NS + "polar_recover"}
            <= set(data[MODEL][3]), "Check the closed example")
    require([g[:2] for g in groups] == [["general", len(general)], ["model", len(lock.closure(data, MODEL))]],
            "Missing separate replay")
    print(f"Unchanged datum, {len(general)} general dependencies, {count} theorem statements checked.")


def driver(stage):
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import FplCubicRecovery")
    script = script.replace(".hs_response_exists]?", ".RH.cubic_recovery]?").replace(
        "Corrupted existence proof", "Corrupted cubic comparison proof")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Audit hooks changed")
    (stage / "CubicCheck.lean").write_text(script.replace(marker, marker + lock.kernel_probe([ENTRY])))
    (stage / "roots").write_text(MODEL + "\n" + JOINT + "hs_member_write")
    (stage / "groups").write_text("general " + ENTRY + "\nmodel " + MODEL)


def run_files(base, files):
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as err:
            if "Another guarded process" not in str(err):
                raise
            time.sleep(0.35)
    try:
        for p in files:
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            for attempt in range(3):
                try:
                    require(base.guard.supervise(cmd, fd) == 0, "Failed " + p.name)
                    break
                except base.guard.Stopped as err:
                    if str(err) != "Resident memory is unavailable or above the guard threshold." or attempt == 2:
                        raise
                    print("Retrying after a stopped memory check", p.name, flush=True)
    finally:
        os.close(fd)


def replay(cache):
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Audit driver changed")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Unexpected base proof archive")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        driver(stage)
        inputs = prior.inputs()[:-1]
        for p in [*inputs, *FILES]:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        if cache:
            for p in inputs:
                require((cache / p.name).read_bytes() == (stage / p.name).read_bytes(),
                        "Selection source mismatch " + p.name)
                shutil.copyfile(cache / (p.stem + ".olean"), stage / (p.stem + ".olean"))
            inputs = []
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            run_files(base, [*inputs, *FILES, Path("CubicCheck.lean")])
            return (stage / "audit.json").read_bytes()
        finally:
            os.chdir(cwd)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--selection-cache", type=Path, help="Reuse matching selection modules before kernel replay")
    options = parser.parse_args()
    stamps = sources()
    kernel = SAVED / "kernel.json.gz"
    manifest = SAVED / "sources.json"
    if options.replay:
        raw = replay(options.selection_cache)
        inspect(raw)
        require(sources() == stamps, "Source changed during replay")
        SAVED.mkdir(parents=True, exist_ok=True)
        kernel.write_bytes(gzip.compress(raw, mtime=0))
        manifest.write_text(json.dumps({"sources": stamps, "kernel": sha(raw)}, indent=2) + "\n")
    else:
        raw = gzip.decompress(kernel.read_bytes())
        require(json.loads(manifest.read_text()) == {"sources": stamps, "kernel": sha(raw)}, "Stale replay")
        inspect(raw)
