"""Replay the earlier library and the two supplementary proofs, serially."""
from pathlib import Path
import hashlib
import json
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / ".build/base"
BUILD = BASE / ".build/compact"
NS = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH."
PROOFS = [ROOT / "checkpoint/RHCheckpoint.lean", HERE / "RHOpposed.lean"]
OUT = ROOT / ".build/opposed-replay.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    found = {}
    for file in PROOFS:
        source = file.read_text()
        names = re.findall(r"^theorem (\w+)", source, re.M)
        if not names or names != re.findall(r"^#print axioms (\w+)", source, re.M):
            raise ValueError("Missing axiom checks")
        if re.search(r"\b(sorry|admit|axiom|unsafe|opaque|partial|def|abbrev)\b", source):
            raise ValueError("Unexpected declaration")
        for number, line in enumerate(source.splitlines(), 1):
            if line.startswith("theorem "):
                name = line.split()[1]
                if name in found:
                    raise ValueError("Repeated theorem")
                found[name] = [str(file.relative_to(ROOT)), number]
    return found


def main():
    if not (BUILD / "AxisReadCheck.lean").is_file():
        raise SystemExit("Run python3 -B audit/check_axisread.py first from the package root.")
    sys.path.insert(0, str(BASE))
    import check as base
    base.need(base.digest(base.LEAN) == base.COMPILER, "Wrong Lean compiler")
    audit = BASE / "tools/Audit.lean"
    base.need(digest(audit) == "e4531030c3aca5c706aa4f67e2a9bdd4a90f4d8f66a864109ed5857c9d68af24",
              "Base kernel driver changed")
    base.need(digest(ROOT / "recovery/RHRecoveryTests.lean") ==
              "5fb65818b39f5dc1d139cccb5b7a1684d80d12dd7430c9c42e47ac70cccbef21", "Historical input changed")
    names = list(sources())
    header = (BUILD / "AxisReadCheck.lean").read_text().split("/- This driver", 1)[0]
    base.need(re.fullmatch(r"(import [\w.]+\s+)+", header) is not None, "Unexpected import header")
    driver = header
    for file in PROOFS:
        driver += re.sub(r"^import [\w.]+$", "", file.read_text(), flags=re.M)
    driver += audit.read_text()[audit.read_text().index("namespace ModularAudit"):].replace(
        ".Joint.hs_response_exists]?", ".Joint.RH.opposed_exists]?")
    roots = BUILD / "axisread-roots"
    base.need(digest(roots) == "cb183d77ab8145e31a81257e712dc61e203106bdf78c86c6083084e3c77fefc5",
              "Unexpected baseline root list")
    for file in [*sorted((ROOT / "axisread").glob("*.lean")), ROOT / "recovery/RHRecoveryTests.lean",
                 ROOT / "normalize/RHNormalizeFour.lean", ROOT / "normalize/RHNormalizeCriterion.lean"]:
        tag = json.loads((BUILD / file.with_suffix(".json").name).read_text())
        base.need(file.read_bytes() == (BUILD / file.name).read_bytes() and
                  digest(BUILD / file.with_suffix(".olean").name) == tag[1], "Rebuild " + file.name)
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    os.environ["LEAN_PATH"] = str(BUILD)
    print("Single worker with RSS guard at", base.BUDGET, "MiB", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.chdir(tmp)
        Path("roots").write_text(roots.read_text().rstrip() + "\n" + "\n".join(NS + n for n in names))
        Path("groups").write_text("\n".join(n + " " + NS + n for n in names))
        Path("OpposedCheck.lean").write_text(driver)
        code = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", "OpposedCheck.lean"])
        base.need(code == 0, "Replay failed")
        Path("audit.json").replace(OUT)
        os.chdir(ROOT)


if __name__ == "__main__":
    main()
