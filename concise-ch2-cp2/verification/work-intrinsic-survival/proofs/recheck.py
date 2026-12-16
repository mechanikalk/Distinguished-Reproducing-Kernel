"""Recheck only the two local proof files with the Lean toolchain. No project module is imported."""
import gzip
import hashlib
import shutil
import tempfile
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SYS = Path(os.environ.get("SURVIVAL_LEAN_ROOT", "/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct")).resolve()
LEAN = SYS / "bin/lean"

def require(test, reason):
    if not test:
        raise RuntimeError(reason)

def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            result.update(block)
    return result.hexdigest()

def main():
    pins = json.loads((HERE / "digests.json").read_text())
    require(digest(LEAN) == pins["lean"], "Lean compiler changed")
    require(digest(HERE / "Check.lean") == pins["checker"], "checker changed")
    env = dict(os.environ, LEAN_SYSROOT=str(SYS), LEAN_PATH=str(HERE))
    env.pop("LEAN_SRC_PATH", None)
    def run(*args):
        return subprocess.check_output([str(LEAN), "-DwarningAsError=true", *args],
            cwd=HERE, env=env, text=True)
    require(set(run("--deps", "Check.lean").splitlines()) ==
            {str(SYS / "lib/lean" / (m+".olean")) for m in ("Init","Lean")}, "unexpected import")
    require(digest(HERE / "Datum.lean") == pins["datum"], "input statement changed")
    require(run("--deps", "Datum.lean").splitlines() ==
            [str(SYS / "lib/lean/Init.olean")], "unexpected import in datum")
    for name in ("Direct", "Survival"):
        file = name+".proof.gz"
        require(digest(HERE / file) == pins[file], "changed proof file "+file)
        with tempfile.TemporaryDirectory() as folder:
            unpacked = Path(folder) / (name+".proof")
            with gzip.open(HERE / file, 'rb') as source, unpacked.open('wb') as dest:
                shutil.copyfileobj(source,dest)
            datum = Path(folder) / "Datum.olean"
            run("Datum.lean","-o",str(datum))
            log = run("--run", "Check.lean", str(unpacked), str(datum))
        require(log == pins[name+".log"] == (HERE / (name+".log")).read_text(), "unexpected replay "+name)
        print(name, log.strip(), flush=True)

if __name__ == "__main__":
    main()
