"""Check the global comparison and its trace equivalence with the pinned replay driver."""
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
SAVED = ROOT / "verification/incidence-line"
sys.path[:0] = [str(ROOT / d) for d in ("audit", "prime-selection")]
import check_exact_line as prior
from check_exact_line import NS, JOINT, require, sha
import check_selection as previous

NEW = [HERE / (name + ".lean") for name in (
    "RHGraphPair", "RHGraphLine", "RHWeakBoundary", "RHWeakEdge", "RHWeakString",
    "RHWeakCover", "RHWeakLine", "RHIncidenceLine", "RHWeakAction", "RHWeakColumns",
    "RHWeakDouble", "RHIncidenceColumns", "RHIncidenceReturn")]
GROUPS = ("graph_null_line", "weak_join_line", "weak_prime_mode", "incidence_line",
          "incidence_column_return", "boundary_match", "weak_edge_forces", "joined_mode_iff", "incidence_probe_iff",
          "incidence_trace_return", "incidence_model")
ROOTS = [NS + "incidence_line", NS + "incidence_model", NS + "incidence_trace_return",
         NS + "incidence_column_return", JOINT + "hs_member_write"]


def files():
    return [*previous.files()[:-1], *NEW]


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
    driver = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import RHIncidenceColumns\nimport RHIncidenceReturn")
    driver = driver.replace(".hs_response_exists]?", ".RH.incidence_line]?").replace(
        "Corrupted existence proof", "Corrupted incidence_line proof").replace(
        "Missing constructed solution", "Missing incidence_line")
    require(ROOTS[0] + "]?" in driver, "Missing corruption target")
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "source files", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        (stage / "IncidenceCheck.lean").write_text(driver)
        (stage / "roots").write_text("\n".join(ROOTS))
        (stage / "groups").write_text("\n".join(k + " " + NS + k for k in GROUPS))
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for p in [*sources, Path("IncidenceCheck.lean")]:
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
    require(set(NEW) == set(HERE.glob("*.lean")), "Check source coverage")
    names = {}
    for path in NEW:
        source = path.read_text()
        decls = re.findall(r"^(theorem|def) (\w+)", source, re.M)
        require([n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", source, re.M),
                "Check axiom reports in " + path.name)
        for kind, n in decls:
            require(n not in names and NS + n in data and data[NS + n][1] == ("theorem" if kind == "theorem" else "definition"),
                    "Check " + n)
            names[n] = path.name

    def hypothesis(src, name):
        return src.split("theorem " + name + " (given : ", 1)[1].split(") :\n", 1)[0]

    reference = hypothesis((ROOT / "polarization/RHPolarSelection.lean").read_text(), "polar_select")
    for name in ("incidence_line", "incidence_column_return", "incidence_trace_return"):
        require(hypothesis((HERE / names[name]).read_text(), name) == reference and
                args[NS + name] == args[NS + "polar_select"], "Changed formal input in " + name)
    require(args[NS + "incidence_model"] == [], "Model must be closed")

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
        if k != "incidence_model":
            require(all(n.split(".")[0] not in {"Nat", "OfNat", "HAdd", "Add", "Mul", "HMul"}
                        and not n.endswith(".DistinctAxis") for n in scope), "Extra foundation in " + k)
    baseline = gzip.decompress((prior.SAVED / "direct-kernel.json.gz").read_bytes())
    require(sha(baseline) == "21d87ae463259ef05885f438628e6138c5a20e408e5d0d79900897e3076f19a7",
            "Changed selection baseline")
    original = {r[0]: r for r in json.loads(baseline)[0]}
    inherited = closure([NS + "polar_select"])
    require(len(inherited) == 3266 and all(data[n] == original[n] for n in inherited),
            "Changed original selection dependencies")
    excluded = {"NormStep", "PacketStep", "Columns", "PathTrace", "Casimir", "area_step",
                "packet_gain", "norm_energy", "Energy", "ProbeWalk", "ProbeTrace", "PrimeProbe",
                "ColumnTests", "probe_step_iff", "residual_trace", "residual_zero"}
    for k in ("graph_null_line", "weak_join_line", "weak_prime_mode", "incidence_line",
              "boundary_match", "weak_edge_forces", "incidence_column_return", "incidence_model"):
        require(not {n.split(".")[-1] for n in scopes[k]} & excluded, "Circular dependency in " + k)
    require(JOINT + "am_star" not in closure([NS + "PullsColumn"]), "Adjoint assumed in column test")
    for k in ("PullsColumn", "GraphPair", "GraphNull", "WeakEdge", "JoinForm", "StationaryForm",
              "AppendEdge", "WeakString", "JoinedMode"):
        require(not {n.split(".")[-1] for n in closure([NS + k])} &
                (excluded | {"Critical", "BoundaryRead", "RepresentsForm", "DiagonalWork"}),
                "Hidden selection in " + k)
    for k in ("graph_null_line", "weak_join_line", "weak_prime_mode"):
        require(JOINT + "hs_decode_pair" in scopes[k], "Missing kernel reading in " + k)
    for k, needed in {
        "incidence_column_return": ["polar_select", "pulls_column_select", "whole_edge_iff", "pulls_column_iff"],
        "graph_null_line": ["graph_diagonal", "graph_skew", "residual_line"],
        "weak_join_line": ["string_diagonal", "weak_edge_diagonal", "graph_skew", "residual_line"],
        "incidence_line": ["polar_select", "graph_null_line", "graph_line_witness",
                           "weak_join_line", "weak_prime_mode", "first_atom"],
        "incidence_model": ["incidence_line", "polar_closed", "polar_recover"],
        "joined_mode_iff": ["weak_midpoint_live", "weak_double_position", "boundary_split",
                            "boundary_match", "string_realize"],
        "incidence_probe_iff": ["incidence_trace_iff", "probe_trace_iff", "weak_edge_forces",
                                "weak_quotient", "weak_edge_scale", "columns_of_string",
                                "string_of_columns", "joined_mode_iff"],
        "incidence_trace_return": ["incidence_probe_iff", "weak_join_line", "polar_select", "weak_prime_mode"]
    }.items():
        require({NS + n for n in needed} <= scopes[k], "Missing step in " + k)
    require(not {NS + n for n in ("probe_critical", "residual_trace", "residual_zero",
                                  "prime_probe_return", "residual_prime_root")} & data.keys(),
            "Unexpected reuse of the old line or existence proof")
    require(not {NS + n for n in ("boundary_split", "weak_edge_forces", "weak_double_position",
                                  "represents_append")} & scopes["weak_join_line"],
            "The direct proof must be independent of the transfer derivation")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "recorded_theorems": count, "groups": groups, "local_declarations": names,
            "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [prior.PATCH, *files()]}}


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use [--replay]")
    saved = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = inventory(saved)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed inventory or source")
    print("Checked", summary["recorded_theorems"], "saved theorem statements.")
    print("All three datum inputs match polar_select. No recurrence in incidence_line. The model is closed.")
    if "--replay" in sys.argv:
        require(replay() == saved, "Fresh replay differs from the ledger")
        print("Fresh kernel replay matches the saved proof inventory.")
