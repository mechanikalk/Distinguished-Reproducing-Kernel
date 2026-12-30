"""Replay a new guarded kernel driver over fully checked local objects.

Use after the guarded compilation in this checkout. Revalidate compiler, flags,
patch, patched source, import chain and object hash for every module. A previous
driver object or audit result is never read.
"""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import sys

if sys.argv[1:] == ["selection"]:
    sys.path.insert(0, str(Path(__file__).resolve().parent / "selection"))
    import check_root as pkg
elif not sys.argv[1:]:
    import check_long as pkg
else:
    raise SystemExit("usage: replay_checked.py [selection]")

from check_long import points, require, sha


def replay():
    sources = points.files(pkg=pkg)
    before = points.fingerprints(sources)
    kinds = points.declarations(sources, pkg)
    base, _ = points.counts.setup(sources)
    print("Waiting for shared guard,", base.BUDGET, "MiB maximum", flush=True)
    with TemporaryDirectory(dir=pkg.CACHE) as tmp, points.coefficient.guarded(base, Path(tmp)) as fd:
        stage = Path(tmp)
        _, signatures = points.counts.setup(sources)
        require(before == points.fingerprints(sources), "Sources changed while waiting for guard")
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        patch = points.prior.PATCH
        subprocess.run(["patch", "-s", "-p1", "-i", str(patch)], check=True, cwd=stage)
        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(patch), base.digest(local),
                   [signatures[d] for d in points.imports(local)]]
            signature = sha(json.dumps(key).encode())
            obj = local.with_suffix(".olean")
            shutil.copyfile(pkg.CACHE / obj.name, obj)
            tag = (pkg.CACHE / obj.name).with_suffix(".json")
            require(json.loads(tag.read_text()) == [signature, base.digest(obj)],
                    "Changed source, import or object for " + p.name)
            signatures[p.stem] = signature

        print("Verified all", len(sources), "compiled modules. Starting new kernel driver.", flush=True)
        target = points.driver(stage, sources, kinds, pkg)
        args = [*base.FLAGS, "-R", ".", "-o", target.stem + ".olean", target.name]
        cmd = base.guard.command(str(base.LEAN), args)
        require(base.guard.supervise(cmd, fd) == 0, "Failed kernel replay")
        require(before == points.fingerprints(sources), "Sources changed during replay")
        return (stage / "audit.json").read_bytes()


def save():
    raw = replay()
    packed = gzip.compress(raw, mtime=0)
    (pkg.CACHE / (pkg.PREFIX + "-kernel.json.gz")).write_bytes(packed)
    result = points.inventory(raw, pkg)
    ledger, saved = pkg.SAVED / "kernel.json.gz", pkg.SAVED / "summary.json"
    if not (ledger.exists() or saved.exists()):
        pkg.SAVED.mkdir(parents=True, exist_ok=True)
        with ledger.open("xb") as out:
            out.write(packed)
        with saved.open("x") as out:
            out.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from ledger")
    require(result == json.loads(saved.read_text()), "Changed inventory or source")
    print("Checked", result["recorded_theorems"], "theorem statements,",
          result["general_theorems"], "in the general proof without Nat.")


if __name__ == "__main__":
    save()
