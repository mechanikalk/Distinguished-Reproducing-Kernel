"""Replay the full kernel from the shared, hash-checked compilation cache.

Require a complete set of locally compiled objects from this package cache.
Check compiler, flags, patch, patched source, import chain and object hash at
every module. Never load a previous driver object or its audit output.
"""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check_polynomial_support as pkg
from check_polynomial_support import points, require, sha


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
        # Check the small direct proof as well as the aggregate on this replay.
        probe = points.lock.kernel_probe([pkg.ENTRY])
        both = points.lock.kernel_probe([pkg.CORE_ENTRY, pkg.ENTRY])
        script = target.read_text()
        require(script.count(probe) == 1, "Missing datum comparison")
        target.write_text(script.replace(probe, both))
        args = [*base.FLAGS, "-R", ".", "-o", target.stem + ".olean", target.name]
        cmd = base.guard.command(str(base.LEAN), args)
        require(base.guard.supervise(cmd, fd) == 0, "Failed kernel replay")
        require(before == points.fingerprints(sources), "Sources changed during replay")
        return (stage / "audit.json").read_bytes()


def save():
    raw = replay()
    packed = gzip.compress(raw, mtime=0)
    (pkg.CACHE / "polynomial-support-kernel.json.gz").write_bytes(packed)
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
