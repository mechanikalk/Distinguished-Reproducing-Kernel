"""Check prime selection and the finite internal line with the pinned replay driver."""
from pathlib import Path
import gzip
import json
import os
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SAVED = ROOT / "verification/prime-selection"
sys.path[:0] = [str(ROOT / d) for d in ("audit", "residual")]
import check_exact_line as prior
from check_exact_line import NS, JOINT, require, sha
from replay_residual import PROOFS

NEW = [HERE / (name + ".lean") for name in (
    "RHPrimeProbe", "RHProbeColumns", "RHProbeAreas", "RHProbeSelection",
    "RHProbeStep", "RHProbeWalk", "RHProbeReturn")]
GROUPS = ("prime_probe_select", "column_tests_iff", "probe_area_iff", "probe_selection",
          "probe_step_iff", "area_recognizes_step",
          "probe_trace_iff", "prime_probe_return", "prime_probe_model")
ROOTS = [NS + "probe_selection", NS + "prime_probe_model", NS + "area_recognizes_step",
         JOINT + "hs_member_write"]


def files():
    return [*prior.inputs()[:-1], *PROOFS, ROOT / "trace-gap/RHGapCount.lean", *NEW]


def replay():
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Check compiler and budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Changed audit driver")
    sources = files()
    external = {m for p in sources for m in re.findall(r"^import (\w+)$", p.read_text(), re.M)}
    providers = {p.name: p for folder in ("axisread", "normalize", "recovery")
                 for p in (ROOT / folder).glob("*.lean")}
    for module in sorted(external - {p.stem for p in sources}):
        built = base.BUILD / (module + ".lean")
        tag = json.loads(built.with_suffix(".json").read_text())
        require(providers.get(built.name, ROOT / built.name).read_bytes() == built.read_bytes()
                and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + module)
    driver = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import RHProbeReturn")
    driver = driver.replace(".hs_response_exists]?", ".RH.probe_selection]?").replace(
        "Corrupted existence proof", "Corrupted probe_selection proof").replace(
        "Missing constructed solution", "Missing probe_selection")
    require(ROOTS[0] + "]?" in driver, "Missing corruption target")
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "source files", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        (stage / "ProbeCheck.lean").write_text(driver)
        (stage / "roots").write_text("\n".join(ROOTS))
        (stage / "groups").write_text("\n".join(k + " " + NS + k for k in GROUPS))
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for p in [*sources, Path("ProbeCheck.lean")]:
                print("Checking", p.name, flush=True)
                args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
                require(base.guard.main(str(base.LEAN), args) == 0, "Failed " + p.name)
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inventory(raw):
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    names = {}
    for path in NEW:
        source = path.read_text()
        decls = re.findall(r"^(theorem|def) (\w+)", source, re.M)
        require([n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", source, re.M),
                "Check axiom reports in " + path.name)
        for kind, n in decls:
            require(n not in names and data[NS + n][1] == ("theorem" if kind == "theorem" else "definition"),
                    "Check " + n)
            names[n] = path.name

    def hypothesis(src, name):
        return src.split("theorem " + name + " (given : ", 1)[1].split(") :\n", 1)[0]

    reference = hypothesis((ROOT / "polarization/RHPolarSelection.lean").read_text(), "polar_select")
    for name in ("probe_selection", "prime_probe_return"):
        require(hypothesis((HERE / names[name]).read_text(), name) == reference and
                args[NS + name] == args[NS + "polar_select"], "Changed formal input in " + name)
    require(args[NS + "prime_probe_model"] == [], "Model must be closed")

    def closure(roots):
        todo, seen = list(roots), set()
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(data[name][3])
        return seen

    require(closure(ROOTS) == data.keys(), "Wrong dependency closure")
    scopes = {k: closure([NS + k]) for k in GROUPS}
    require([g[0] for g in groups] == list(GROUPS), "Wrong groups")
    for k, size, proofs, _ in groups:
        scope = scopes[k]
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong group " + k)
        if k != "prime_probe_model":
            require(all(n.split(".")[0] not in {"Nat", "OfNat", "HAdd", "Add", "Mul", "HMul"}
                        and not n.endswith(".DistinctAxis") for n in scope), "Extra foundation in " + k)
    baseline = gzip.decompress((prior.SAVED / "direct-kernel.json.gz").read_bytes())
    require(sha(baseline) == "21d87ae463259ef05885f438628e6138c5a20e408e5d0d79900897e3076f19a7",
            "Changed selection baseline")
    original = {r[0]: r for r in json.loads(baseline)[0]}
    inherited = closure([NS + "polar_select"])
    require(len(inherited) == 3266 and all(data[n] == original[n] for n in inherited),
            "Changed original selection dependencies")
    selection = scopes["probe_selection"]
    excluded = {"NormStep", "PacketStep", "Columns", "PathTrace", "Casimir", "area_step",
                "packet_gain", "norm_energy", "ProbeWalk", "ProbeTrace", "Critical"}
    require(not {n.split(".")[-1] for n in selection} & excluded, "Circular selection")
    required = {"polar_select", "prime_probe_select", "probe_columns_iff", "column_tests_iff", "probe_area_iff"}
    require({NS + n for n in required} | {JOINT + "hs_decode_pair"} <= selection,
            "Missing geometric selection")
    for k, needed in {
        "area_recognizes_step": ["probe_step_iff", "probe_area_iff", "NormStep"],
        "probe_trace_iff": ["gap_count", "residual_prime_edge", "probe_step_iff",
                            "probe_to_columns", "columns_to_probe"],
        "prime_probe_return": ["probe_trace_iff", "polar_select", "residual_trace", "residual_prime_root"],
        "prime_probe_model": ["prime_probe_return", "polar_recover", "polar_closed"],
    }.items():
        require({NS + n for n in needed} <= scopes[k], "Missing step in " + k)
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "recorded_theorems": count, "groups": groups, "local_declarations": names,
            "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [prior.PATCH, *files()]}}


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use [--replay]")
    saved = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = inventory(saved)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed inventory or source")
    print("Checked", summary["recorded_theorems"], "saved theorem statements.")
    print("Both inputs match polar_select. No recurrence in probe_selection. The model is closed.")
    if "--replay" in sys.argv:
        require(replay() == saved, "Fresh replay differs from the ledger")
        print("Fresh kernel replay matches the saved proof inventory.")
