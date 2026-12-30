"""Replay the finite trace results and support lemmas with one guarded Lean worker."""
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

OUT = ROOT / ".build/residual-replay"
OLD = ROOT / "verification/polarization/kernel.json.gz"
SUPPORT = [ROOT / "support-test" / ("RHSupport" + name + ".lean")
           for name in ("Diagonal", "Axis", "Decide")]
PROOFS = [HERE / ("RHResidual" + name + ".lean") for name in
          ("Square", "Identity", "Sharp", "Line", "Edge", "Pass", "Limit", "Cover", "Root", "Return")]
SOURCES = SUPPORT + PROOFS
GROUPS = ["residual_identity", "residual_criterion", "residual_trace", "residual_closed",
          "residual_prime_root", "residual_return", "residual_model", "support_stability"]


def sources():
    hashes, names = {}, {}
    for path in SOURCES:
        src = path.read_text()
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|classical|Classical|propext|sorryAx)\b",
                              src), "Unexpected source in " + path.name)
        require(re.findall("^namespace (.+)$", src, re.M) == [NS[:-1]], "Unexpected namespace")
        decls = re.findall(r"^(theorem|def|abbrev|inductive|structure) (\w+)", src, re.M)
        reports = re.findall(r"^#print axioms (\w+)$", src, re.M)
        require(decls == [("theorem", s) for s in reports] and reports, "Check " + path.name)
        for short in reports:
            require(NS + short not in names, "Duplicate proof")
            names[NS + short] = path.name
    def hypothesis(src, n):
        return src.split("theorem " + n + " (given : ", 1)[1].split(") :\n", 1)[0]
    require(hypothesis(PROOFS[-1].read_text(), "residual_return") ==
            hypothesis(prior.SOURCES[-1].read_text(), "polar_select"), "Different input")
    return hashes, names


def replay(names, earlier):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    files = prior.HISTORICAL + prior.SOURCES + SOURCES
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
               "RHPolarSelection RHSupportDecide RHResidualReturn").split()
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n" +
                "".join("import " + name + "\n" for name in imports))
    driver = driver.replace(pivot.TARGET, NS + "residual_return").replace("selected_inverse", "residual_return")
    require("residual_return]?" in driver, "Missing corruption test")
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            for path in files:
                Path(path.name).write_bytes(path.read_bytes())
            Path("ResidualCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join([n for n, *_ in earlier] + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["ResidualCheck.lean"]]:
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
    for key in ("residual_trace", "residual_closed", "residual_prime_root", "residual_return"):
        require(not deps[key] & {"DistinctAxis", "trace_line", "trace_closed", "first_trace",
                                 "edge_positive", "image_cover", "cover_iff"}, "Name equality used in " + key)
    require({"residual_trace", "residual_closed", "residual_prime_root", "residual_identity",
             "polar_select", "residual_criterion"} <= deps["residual_return"], "Missing theorem link")
    require(not any(n.startswith("support_") for n in deps["residual_return"]), "Imported support test")
    entry = types[NS + "residual_return"][1]
    require(entry == types[NS + "polar_select"][1] and [a[0] for a in entry if a[1]] == ["given"],
            "Changed outer premises")
    require(not types[NS + "residual_model"][1], "Unexpected model parameter")
    extras = data.keys() - {r[0] for r in old} - names.keys()
    require(all(n.rsplit(".", 1)[0] in names and re.fullmatch(r"match_\d+", n.split(".")[-1])
                and data[n][1] == "definition" for n in extras), "Unexpected new dependency")
    summary = dict(source_sha256=hashes, kernel_sha256=hashlib.sha256(raw).hexdigest(), declarations=len(rows),
                   recorded_statements=count, prior_statements=len(bind), extra_recursors=recursors, groups=groups,
                   contains_distinct_axis={s: "DistinctAxis" in deps[s] for s in GROUPS},
                   outer_proposition_binders={n.removeprefix(NS): [arg[0] for arg in types[n][1] if arg[1]]
                                              for n in names})
    return json.dumps(summary, indent=2, ensure_ascii=False).encode() + b"\n"


def main():
    hashes, names = sources()
    saved = OLD.read_bytes()
    require(hashlib.sha256(saved).hexdigest() ==
            "fd07ef8872bcf9fe7601c2e3a274c60d161db4b79a9a82440694d9a7431e3b3f", "Different prior ledger")
    old, bind = json.loads(gzip.decompress(saved))[:2]
    if sys.argv[1:] == ["--inventory"]:
        path = ROOT / "verification/residual"
        raw = gzip.decompress((path / "kernel.json.gz").read_bytes())
        require((path / "totals.json").read_bytes() == inspect(raw, hashes, names, old, bind), "Stale audit")
        log = (path / "replay.txt").read_text()
        require("Corrupted residual_return proof rejected" in log and "depends on axioms:" not in log
                and all(log.count("'" + n + "' does not depend on any axioms") == 1 for n in names),
                "Missing axiom or corruption check")
        print("Checked the saved kernel inventory and source hashes.")
        return
    require(len(sys.argv) == 1, "Expected --inventory or no arguments")
    raw = replay(names, old)
    require((hashes, names) == sources(), "Sources changed during replay")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    (OUT / "totals.json").write_bytes(inspect(raw, hashes, names, old, bind))
    print("Checked", len(names), "new proofs. Results in", OUT)


if __name__ == "__main__":
    main()
