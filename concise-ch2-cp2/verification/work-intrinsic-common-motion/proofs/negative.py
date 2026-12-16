"""Make sure the independently written inputs really are checked against the proof."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from recheck import HERE, SYS, LEAN, digest, require


def main():
    pins = json.loads((HERE / "digests.json").read_text())
    for file, key in ((LEAN, "lean"), (HERE / "Check.lean", "checker"),
                      (HERE / "Datum.lean", "datum"), (HERE / "Direct.proof.gz", "Direct.proof.gz")):
        require(digest(file) == pins[key], "changed " + key)
    original = (HERE / "Datum.lean").read_text()
    cases = (
        ("Moving", "∧ J x≠x", "∧ J x=x"),
        ("Shared", "→ Redo K e U x a b", "→ Redo K e U a x b"),
        ("Reporting", "→ v=x) ∧ Shows", "→ v=e) ∧ Shows"),
    )
    with tempfile.TemporaryDirectory(prefix="common-tests-") as folder:
        work = Path(folder)
        env = {k:v for k,v in os.environ.items() if not k.startswith(("LEAN","LAKE","ELAN"))}
        env.update(LEAN_SYSROOT=str(SYS), LEAN_PATH=folder)
        with gzip.open(HERE / "Direct.proof.gz", "rb") as src, (work / "Direct.proof").open("wb") as dst:
            shutil.copyfileobj(src, dst)
        shutil.copyfile(HERE / "Check.lean", work / "Check.lean")
        for label, old, new in cases:
            require(original.count(old) == 1, "ambiguous mutation " + label)
            (work / "Datum.lean").write_text(original.replace(old, new))
            cmd = [str(LEAN), "-DwarningAsError=true"]
            subprocess.run([*cmd, "Datum.lean", "-o", "Datum.olean"],
                           cwd=work, env=env, check=True)
            result = subprocess.run([*cmd, "--run", "Check.lean", "Direct.proof", "Datum.olean"],
                                    cwd=work, env=env, capture_output=True, text=True)
            log = result.stdout + result.stderr
            require(result.returncode and "Different formula" in log and "Common." + label in log,
                    f"unexpected mutation result for {label} {log}")
            print("Rejected changed " + label, flush=True)


if __name__ == "__main__":
    main()
