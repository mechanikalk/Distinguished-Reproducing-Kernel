"""Check the symmetry examples using pinned sources and a temporary Lean build."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import re
import tempfile


HERE = Path(__file__).resolve().parent
if os.environ.get("CONCISE_CH2_CP2"):
    PROJECT = Path(os.environ["CONCISE_CH2_CP2"]).expanduser().resolve()
elif len(HERE.parents) > 4:
    PROJECT = HERE.parents[4] / "concise-ch2-cp2"
else:
    PROJECT = HERE.parent / "concise-ch2-cp2"
if not (PROJECT / "verification").is_dir():
    raise SystemExit("Set CONCISE_CH2_CP2 to the concise-ch2-cp2 checkout with compiled checkpoints.")
LEAN = ["elan", "run", "leanprover/lean4:v4.29.1", "lean"]
CHECKPOINTS = (
    ("work-native-polar-positivity", "NativePositiveSolution",
     "4d918c5553515c49afe0f75b106329bb7010b95e5a2dae1c4a89d70b26236bc5"),
    ("work-native-polar-laws", "NativePolarLawSolution",
     "765357bcb5f9838bb8d5dcc0a5005a2a84b304920146b4749de98a9627d9bcf7"),
    ("work-native-intrinsic-recovery", "NativeLocalSolution",
     "953d6dfa2409e1d489db3288d3e13fdc5f25e03619fbf6e32bcb660829521c4e"),
    ("work-native-incidence-steps", "NativeStepSolution",
     "9c277415d92fa1679cd0e883e4122902408295f1e375c3ddb50f9daef74d76cf"),
)


def checked_paths(directory, module, expected):
    """Verify both the source and the cache of each module in this checkpoint."""
    base = PROJECT / "verification" / directory
    checkpoint = (base / "checkpoint.json").read_bytes()
    if hashlib.sha256(checkpoint).hexdigest() != expected:
        raise SystemExit(f"Unexpected checkpoint in {base}")
    rows = json.loads(checkpoint)["modules"]
    entry = next(row for row in rows if row["module"] == module)
    recorded = Path(entry["source"]).parents[2]
    for row in rows:
        for field in ("source", "artifact", "build_result"):
            path = PROJECT / Path(row[field]).relative_to(recorded)
            if hashlib.sha256(path.read_bytes()).hexdigest() != row[field + "_sha256"]:
                raise SystemExit(f"Checkpoint mismatch in {path}")

    # Receipts mix relative paths and absolute paths from the original checkout.
    # Rebase only project paths. Elan supplies its own standard library.
    receipt = PROJECT / Path(entry["build_result"]).relative_to(recorded)
    search = json.loads(receipt.read_text())["LEAN_PATH"]
    return [str(PROJECT / p.relative_to(recorded)) for item in search.split(os.pathsep)
            if (p := recorded / item).is_relative_to(recorded)]


CLOSURE = Path("Drk/Papers/DistinguishedReproducingKernel/Closure.lean")
CLOSURE_HASH = "30359d1514b23e565577f4277b8de3301007d6f35eca5219f1680af7606542b3"
MODULES = ("AllRelations", "Six", "PairOrbits", "Selection", "Event", "Group", "Four", "NoBox",
           "Rigidity", "FixedMarks", "Results", "Weights", "Pairing", "Joint",
           "JointSelection", "ThroughKernel", "JointHistory", "JointResults",
           "Dyads", "Domain", "DomainWeights", "DomainScale", "BooleanDomain",
           "ProfileRealization", "InternalDomain", "DomainHistory", "Pointwise", "DomainResults",
           "Unnamed", "PrimitiveLinear", "PrimitiveSections", "Primitive", "PrimitiveIdeal",
           "PrimitiveSpace", "PrimitiveExamples")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'[^'\n]+' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$",
                    re.MULTILINE)


def compile_lean(path, root, tmp, env):
    out = tmp / path.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    p = subprocess.run(LEAN + ["-DwarningAsError=true", "-o", str(out), str(path)],
                       cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        sys.exit(f"{path} failed\n{p.stdout}")
    return p.stdout


def check():
    paths = [path for entry in CHECKPOINTS for path in checked_paths(*entry)]
    if os.environ.get("FPL_V2"):
        root = Path(os.environ["FPL_V2"]).expanduser().resolve()
    else:
        root = next((p for p in (HERE, *HERE.parents) if (p / CLOSURE).is_file()), None)
    if root is None or not (root / CLOSURE).is_file():
        sys.exit(f"Set FPL_V2 to the project containing {CLOSURE}.")
    if hashlib.sha256((root / CLOSURE).read_bytes()).hexdigest() != CLOSURE_HASH:
        sys.exit(f"Unexpected source in {root / CLOSURE}")
    reports = []
    with tempfile.TemporaryDirectory(prefix="symmetry-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys([tmp, *paths])))
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_SYSROOT", None)
        compile_lean(CLOSURE, root, Path(tmp), env)
        for module in MODULES:
            source = Path(module + ".lean")
            code = (HERE / source).read_text()
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
                sys.exit(f"Unexpected declaration or tactic in {source}")
            output = compile_lean(source, HERE, Path(tmp), env)
            entries = REPORT.findall(output)
            if not entries or len(entries) != len(re.findall(r"^#print axioms ", code, re.M)):
                sys.exit(f"Missing axiom reports in {source}\n{output}")
            for entry in entries:
                extra = {item.strip() for item in entry.split(",") if item.strip()} - ALLOWED
                if extra:
                    sys.exit(f"Unexpected axioms in {source}: {sorted(extra)}")
            reports.append(output)
    return "".join(reports)


if __name__ == "__main__":
    current = check()
    recorded = (HERE / "axioms.txt").read_text()
    if current != recorded:
        diff = difflib.unified_diff(recorded.splitlines(True), current.splitlines(True),
                                    fromfile="axioms.txt", tofile="Lean output")
        sys.exit("".join(diff))
    count = len(REPORT.findall(current))
    empty = current.count("does not depend on any axioms")
    print(f"PASS  Lean 4.29.1 checked Closure and {len(MODULES)} modules. "
          f"Matched {count} axiom reports ({empty} empty).")
