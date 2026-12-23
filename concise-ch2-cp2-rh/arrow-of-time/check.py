"""Recheck both results with the shared project guard. Run python3 -B check.py."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import os
import sys

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "abc-internal"
# Reuse the pinned foundation and auditor infrastructure. No abc module is imported.
SUPPORT = {
    "support/terms.gz": "23ae8d7c7a5b62598b1e46f086d20dd0411b34dc7053f69391c230048549a6fe",
    "audit/Load.lean": "0935f15f18debb10195f3bf3af7a4a6e89f66f64a95e89cea29aa28fc55ceecf",
    "audit/runner.py": "63a05b7654aa71b88ae9d4d03532ce8d0a3552138a6e53afe89c2868d245c088",
    "audit/lean_guard.py": "9b7661e4fad78452da7b9a65bb547816d22d71e2be8339209415e982c3ade4b0",
}
PROOFS = {
    "ArrowGeometry": "Basis",
    "ArrowMeasurements": "ArrowGeometry",
    "ArrowHistory": "ArrowMeasurements",
    "ArrowPaired": "ArrowHistory",
    "ThermalFeedbackComparison": "ArrowPaired",
    "ThermalReconstruction": "ArrowPaired",
}


def prepare(stage):
    for name, expected in SUPPORT.items():
        data = (SHARED / name).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError("Unexpected shared dependency " + name)
        if name.endswith(".gz"):
            (stage / "terms").write_bytes(gzip.decompress(data))
        else:
            target = "Basis.lean" if name == "audit/Load.lean" else Path(name).name
            (stage / target).write_bytes(data)
    if {p.stem for p in HERE.glob("*.lean")} != set(PROOFS):
        raise ValueError("Proof files do not match the replay list")
    for name, dependency in PROOFS.items():
        path = HERE / (name + ".lean")
        source = path.read_text()
        header, marker, _ = source.partition("set_option autoImplicit false")
        if not marker or header.splitlines()[0] != "import " + dependency or any(
            line.strip().startswith("import ") for line in header.splitlines()[1:]
        ):
            raise ValueError("Check the proof import in " + path.name)
        (stage / path.name).write_text(source)
    (stage / "Replay.lean").write_bytes((HERE / "audit/Replay.lean").read_bytes())


def main():
    previous = Path.cwd()
    with TemporaryDirectory(prefix="arrow-of-time-") as tmp:
        stage = Path(tmp).resolve()
        prepare(stage)
        sys.path.insert(0, str(stage))
        os.environ["LEAN_PATH"] = str(stage)
        os.chdir(stage)
        try:
            import runner
            import lean_guard
            lean_guard.LEAN_MB = lean_guard.RSS_MB = 7500
            print("Checked shared files. Lean 4.29.1, one worker, 7500 MiB guard.", flush=True)
            runner.compile_all(["Basis", *PROOFS, "Replay"])
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main()
