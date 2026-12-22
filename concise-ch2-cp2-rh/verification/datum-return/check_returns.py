"""Check the two native return proofs against the original selection in isolation."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

DRIVER = Path(__file__).resolve().parent
HERE = DRIVER.parents[1]
SELECTION = "4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69"
PACKAGES = ("reciprocal-return", "adjoint-return")


def stage_sources(stage, build_base):
    # Only read Git objects. No checkout, network access or change to the selection.
    paths = ["*.lean", "*.py", "audit/direct-cycle.patch",
             "verification/exact-line/direct-sources.json",
             "verification/exact-line/direct-kernel.json.gz",
             "verification/incidence-line/kernel.json.gz"]
    if build_base:
        paths.extend(["audit", "verification/*/inventory.tsv"])
    with tempfile.TemporaryFile() as tar:
        subprocess.run(["git", "archive", SELECTION + ":concise-ch2-cp2-rh", "--", *paths],
                       cwd=HERE.parent, stdout=tar, check=True)
        tar.seek(0)
        subprocess.run(["tar", "-xf", "-"], stdin=tar, cwd=stage, check=True)
    for script in ("datum_lock.py", "test_datum_lock.py"):
        shutil.copyfile(DRIVER / "audit" / script, stage / "audit" / script)
    for pkg in PACKAGES:
        shutil.copytree(HERE / pkg, stage / pkg, ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(HERE / "verification" / pkg, stage / "verification" / pkg)


def check(stage, replay, prepared):
    def run(*args):
        subprocess.run([sys.executable, "-B", *args], cwd=stage, check=True)

    run("audit/datum_lock.py")
    run("audit/test_datum_lock.py")
    for pkg in PACKAGES:
        run(pkg + "/check_return.py")
    run("reciprocal-return/test_return.py")
    if not replay:
        return

    # The upstream builder verifies the compiler, proof archive and kernel driver.
    # Reuse only the compiled predecessors when explicitly requested.
    if prepared:
        run("-c", "import verify; verify.foundation()")
        cache = stage / ".build/base/.build/compact"
        cache.parent.mkdir(exist_ok=True)
        cache.symlink_to(prepared.resolve(strict=True), target_is_directory=True)
    else:
        run("-c", """
import sys
sys.path.insert(0, "audit")
import check_axisread as upstream
base = upstream.verify.foundation()
import replay
# The historical builder inventories the 837 root modules preceding these two
# later applications. Keep their original bytes for the subsequent datum audit.
later = [upstream.ROOT / f for f in ("ExactReturn.lean", "RHExactLine.lean")]
for p in later:
    p.rename(upstream.ROOT / ".build" / p.name)
locations, leaves = upstream.local_sources(base, replay)
upstream.run(base, replay, locations, leaves)
for p in later:
    (upstream.ROOT / ".build" / p.name).rename(p)
""")
    run("reciprocal-return/check_return.py", "--replay")
    run("adjoint-return/check_return.py", "--replay")
    print("Both return proofs match their saved kernel inventories.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Rebuild and replay both native proofs")
    parser.add_argument("--prepared", type=Path, help="Reuse an existing .build/base/.build/compact")
    opts = parser.parse_args()
    if opts.prepared and not opts.replay:
        parser.error("--prepared requires --replay")
    # verify.foundation() locates the pinned modular proof in the parent repository.
    with tempfile.TemporaryDirectory(dir=HERE.parent, prefix=".return-check-") as tmp:
        root = Path(tmp)
        stage_sources(root, opts.replay and not opts.prepared)
        check(root, opts.replay, opts.prepared)
