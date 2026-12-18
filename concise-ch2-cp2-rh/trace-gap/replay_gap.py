"""Replay the normalized trace bound and measured limit with one guarded Lean worker."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "polarization"))
import replay_polarization as prior
from replay_polarization import NS, BASE, require, pivot

sys.path.insert(0, str(ROOT / "residual"))
import replay_residual as previous

OUT = ROOT / ".build/trace-gap-replay"
OLD = ROOT / "verification/residual/kernel.json.gz"
PROOFS = [HERE / ("RHGap" + name + ".lean") for name in
          ("Count", "Cone", "Step", "Columns", "Pair", "Weights", "Estimate", "Bound", "Small",
           "Radius", "Change", "Limit", "Sharp", "Return")]
SOURCES = PROOFS
GROUPS = ["gap_pair", "gap_bound", "gap_small", "gap_limit", "gap_approach", "gap_sharp",
          "gap_return", "gap_model"]
DEFS = {"WorkCone", "TraceDecay"}


def sources():
    for package, module in [("polarization", prior), ("residual", previous)]:
        totals = json.loads((ROOT / "verification" / package / "totals.json").read_bytes())
        require(module.sources()[0] == totals["source_sha256"], "Stale " + package + " sources")
    hashes, names = {}, {}
    for path in SOURCES:
        src = path.read_text()
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|classical|Classical|propext|sorryAx)\b",
                              src), "Unexpected source in " + path.name)
        require(re.findall("^namespace (.+)$", src, re.M) == [NS[:-1]], "Unexpected namespace")
        decls = re.findall(r"^(theorem|def|abbrev|inductive|structure) (\w+)", src, re.M)
        reports = re.findall(r"^#print axioms (\w+)$", src, re.M)
        require(decls == [("def" if s in DEFS else "theorem", s) for s in reports] and reports, "Check " + path.name)
        for short in reports:
            require(NS + short not in names, "Duplicate proof")
            names[NS + short] = path.name
    def hypothesis(src, n):
        return src.split("theorem " + n + " (given : ", 1)[1].split(") :\n", 1)[0]
    require(hypothesis(PROOFS[-1].read_text(), "gap_return") ==
            hypothesis(prior.SOURCES[-1].read_text(), "polar_select"), "Different input")
    return hashes, names


def replay(names, earlier):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    files = prior.HISTORICAL + prior.SOURCES + previous.SOURCES + SOURCES
    local = {file.stem for file in files}
    providers = {path.name: path for folder in ("axisread", "normalize", "recovery")
                 for path in (ROOT / folder).glob("*.lean")}
    for path in files:
        for module in re.findall(r"^import (\w+)$", path.read_text(), re.M):
            if module in local:
                continue
            built = base.BUILD / (module + ".lean")
            tag = json.loads(built.with_suffix(".json").read_text())
            require(providers.get(built.name, ROOT / built.name).read_bytes() == built.read_bytes()
                    and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + module)
    imports = ("RHViewsBoundary RHViewsSelection RHDirectionalSelection RHTraceSelection RHLockSelection "
               "RHMotionComparison RHOverlapSelection RHPencilSelection RHStableReturn RHAffineReturn "
               "RHPolarSelection RHSupportDecide RHResidualReturn RHGapReturn").split()
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n" +
                "".join("import " + name + "\n" for name in imports))
    driver = driver.replace(pivot.TARGET, NS + "gap_return").replace("selected_inverse", "gap_return")
    require("gap_return]?" in driver, "Missing corruption test")
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            for path in files:
                Path(path.name).write_bytes(path.read_bytes())
            Path("TraceGapCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join([n for n, *_ in earlier] + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["TraceGapCheck.lean"]]:
                result = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", *args])
                require(result == 0, "Failed " + args[-1])
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inspect(raw, hashes, names, old, bind):
    rows, statements, groups, recursors, count = json.loads(raw)
    data = {row[0]: row for row in rows}
    types = {row[0]: row for row in statements}
    require(len(data) == len(rows) and len(types) == count == len(statements), "Invalid count")
    require({n for n, kind, *_ in rows if kind == "theorem"} == types.keys(), "Unrecorded proof")
    require(all(data.get(r[0]) == r for r in old) and all(types.get(r[0]) == r for r in bind),
            "A prior signature or dependency changed")
    for n, kind, _, deps, constants in rows:
        require(kind in {"theorem", "definition", "constructor", "inductive", "recursor"}
                and set(constants) <= set(deps) <= data.keys()
                and not n.startswith(("Mathlib", "Classical.", "Drk", "sorryAx")), "Bad dependency " + n)
    require({n.removeprefix(NS) for n in names if data[n][1] == "definition"} == DEFS
            and all(data[n][1] in {"theorem", "definition"} for n in names), "Unexpected definition")
    require([row[0] for row in groups] == GROUPS, "Incomplete subset replay")
    deps = {}
    for key, size, proofs, _ in groups:
        todo, seen = [NS + key], set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][3])
        require(len(seen) == size and len(seen & types.keys()) == proofs, "Bad subset " + key)
        deps[key] = {n.split(".")[-1] for n in seen}
    for key in GROUPS[:-1]:
        require(not deps[key] & {"DistinctAxis", "trace_line", "trace_closed", "first_trace",
                                 "edge_positive", "image_cover", "cover_iff"}, "Name equality used in " + key)
    require({"gap_bound", "gap_limit", "gap_approach", "gap_pair", "gap_sharp", "gap_exact",
             "gap_small", "polar_select", "residual_identity"} <= deps["gap_return"], "Missing theorem link")
    require({"area_step", "double_column", "residual_edge", "gap_backward", "gap_forward"}
            <= deps["gap_pair"], "Missing path energy supplier")
    require(not ({"TraceApproach", "residual_closed", "residual_trace", "gap_approach",
                  "residual_prime_root", "gap_exact"} & deps["gap_limit"]), "Used exact roots in limit")
    require("gap_bound" in deps["gap_limit"], "Missing quantitative bound")
    require(set(n.split(".")[-1] for n in names) <= deps["gap_return"] | {"gap_model"},
            "Unused source declaration")
    require(not any(n.startswith("support_") for n in deps["gap_return"]), "Imported support test")
    entry = types[NS + "gap_return"][1]
    require(entry == types[NS + "polar_select"][1] and [a[0] for a in entry if a[1]] == ["given"],
            "Changed outer premises")
    require(not types[NS + "gap_model"][1], "Unexpected model parameter")
    extras = data.keys() - {r[0] for r in old} - names.keys()
    require(all(n.rsplit(".", 1)[0] in names and re.fullmatch(r"match_\d+", n.split(".")[-1])
                and data[n][1] == "definition" for n in extras), "Unexpected new dependency")
    summary = dict(source_sha256=hashes, kernel_sha256=hashlib.sha256(raw).hexdigest(), declarations=len(rows),
                   recorded_statements=count, prior_statements=len(bind), extra_recursors=recursors, groups=groups,
                   contains_distinct_axis={s: "DistinctAxis" in deps[s] for s in GROUPS},
                   outer_proposition_binders={n.removeprefix(NS): [arg[0] for arg in types[n][1] if arg[1]]
                                              for n in names if n in types},
                   no_outer_proposition_binders=sum(not any(b[1] for b in row[1]) for row in statements),
                   new_definitions=sorted(DEFS))

    def table(local):
        lines = ["declaration\tproposition_binders\tother_binders\ttype"]
        for name in sorted(types):
            if local and name not in names:
                continue
            args = types[name][1]
            lists = [", ".join(a[0] for a in args if a[1] == p) for p in (True, False)]
            label, statement = name, " ".join(data[name][2].split())
            if local:
                label, statement = name.removeprefix(NS), statement.replace(NS, "")
            lines.append("\t".join([label, *lists, statement]))
        return ("\n".join(lines) + "\n").encode()

    return {"totals.json": json.dumps(summary, indent=2, ensure_ascii=False).encode() + b"\n",
            "hypotheses.tsv": table(True), "theorems.tsv.gz": gzip.compress(table(False), mtime=0)}


def main():
    hashes, names = sources()
    saved = OLD.read_bytes()
    require(hashlib.sha256(saved).hexdigest() ==
            "13997c36c0138508b560fb1a5aa5e5371a92923162e5c1989500ad695e629885", "Different prior ledger")
    old, bind = json.loads(gzip.decompress(saved))[:2]
    if sys.argv[1:] == ["--inventory"]:
        path = ROOT / "verification/trace-gap"
        raw = gzip.decompress((path / "kernel.json.gz").read_bytes())
        for file, result in inspect(raw, hashes, names, old, bind).items():
            actual = (path / file).read_bytes()
            if file.endswith(".gz"):
                actual, result = gzip.decompress(actual), gzip.decompress(result)
            require(actual == result, "Stale " + file)
        log = (path / "replay.txt").read_text()
        require("Corrupted gap_return proof rejected" in log and "depends on axioms:" not in log
                and all(log.count("'" + n + "' does not depend on any axioms") == 1 for n in names),
                "Missing axiom or corruption check")
        print("Checked the saved kernel inventory and source hashes.")
        return
    require(len(sys.argv) == 1, "Expected --inventory or no arguments")
    raw = replay(names, old)
    require((hashes, names) == sources(), "Sources changed during replay")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    for file, result in inspect(raw, hashes, names, old, bind).items():
        (OUT / file).write_bytes(result)
    print("Checked", len(names), "new declarations. Results in", OUT)


if __name__ == "__main__":
    main()
