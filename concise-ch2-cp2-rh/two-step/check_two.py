"""Build the adjunct in a private stage, or freshly replay it with the Arrow audit."""
import argparse
import fcntl
import gzip
import json
import os
from pathlib import Path
import re
import sys
from hashlib import sha256

HERE = Path(__file__).resolve().parent
ARROW = HERE.parent / "arrow-of-time"
STAGE = HERE / ".stage"
sys.path.insert(0, str(ARROW))
import check as arrow

ROOTS = ["thermal_trace_one", "thermal_trace_blank", "trace_stages"]
EXTENSION = ["TraceAdjoints", "TraceBlank", "TraceCross", "TraceLabel", "TraceOne", "TraceStages"]


def audit_driver():
    """Extend only the three lists of inputs to the pinned audit and its import."""
    path = STAGE / "Replay.lean"
    text = path.read_text()
    for old, new in [
        ("import ThermalThree", "import TraceStages"),
        ("thermal_three_from_datum]", "thermal_three_from_datum, " +
         ", ".join("scope ++ `" + n + "_from_datum" for n in ROOTS) + "]"),
        ("thermal_three_witness]", "thermal_three_witness, " +
         ", ".join("scope ++ `" + n + "_witness" for n in ROOTS) + "]"),
        ("`ThermalThree]", "`ThermalThree, " + ", ".join("`" + m for m in EXTENSION) + "]")
    ]:
        arrow.require(text.count(old) == 1, "Unexpected replay driver layout")
        text = text.replace(old, new)
    path.write_text(text)


def run(targets, replay):
    STAGE.mkdir(exist_ok=True)
    with (STAGE / "lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        arrow.saved()
        arrow.prepare(STAGE)
        sys.path.insert(0, str(STAGE))
        os.environ["LEAN_PATH"] = str(STAGE)
        os.chdir(STAGE)
        import runner, lean_guard
        lean_guard.LEAN_MB = lean_guard.RSS_MB = 7500
        modules = ["Basis", *arrow.PROOFS]

        def add(name):
            if name in modules:
                return
            arrow.require(name in EXTENSION, "Unknown proof module " + name)
            src = (HERE / (name + ".lean")).read_text()
            deps = re.findall(r"^\s*import[ \t]+([^\n]+)$", src, re.M)
            want = EXTENSION[:-1] if name == "TraceStages" else ["ThermalThree"]
            arrow.require(deps == want, "Unexpected imports in " + name)
            for dep in deps:
                add(dep)
            (STAGE / (name + ".lean")).write_text(src)
            modules.append(name)

        for name in targets:
            add(name.removesuffix(".lean"))
        if replay:
            add("TraceStages")
            audit_driver()
            (STAGE / "local.json").unlink(missing_ok=True)
        pending, hashes = [], {}
        for name in modules:
            src = (STAGE / (name + ".lean")).read_bytes()
            deps = [hashes[d] for d in re.findall(r"^import +([A-Za-z0-9.]+)", src.decode(), re.M)
                    if d in hashes]
            hashes[name] = sha256(src + "".join(deps).encode()).hexdigest()
            record = STAGE / (name + ".hash")
            if (replay or not record.exists() or record.read_text() != hashes[name]
                    or not (STAGE / (name + ".olean")).exists()):
                pending.append(name)
                record.unlink(missing_ok=True)
        if pending:
            runner.compile_all(pending + (["Replay"] if replay else []))
        for name in pending:
            (STAGE / (name + ".hash")).write_text(hashes[name])
        for name in set(modules).intersection(EXTENSION):
            source = name + ".lean"
            arrow.require((HERE / source).read_bytes() == (STAGE / source).read_bytes(),
                          "Source changed during check " + name)
        if replay:
            original = json.loads(gzip.decompress((ARROW / "audit/local.json.gz").read_bytes()))
            rows = json.loads((STAGE / "local.json").read_bytes())
            current = {r[0]: r for r in rows}
            arrow.require(all(current.get(r[0]) == r for r in original), "Changed Arrow ledger")
            print(f"Verified {len(original)} original and {len(rows)-len(original)} new declarations.")
        print(f"Checked {len(modules)} modules, rebuilt {len(pending)}.", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--replay", action="store_true", help="Clean rebuild and zero-trust kernel replay")
    cli.add_argument("modules", nargs="*", default=["TraceStages"])
    args = cli.parse_args()
    run(args.modules, args.replay)
