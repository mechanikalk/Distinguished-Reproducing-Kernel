"""Replay the finite matrix theorems and compare every previous directional proof."""
from collections import Counter
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "trace-pivot"))
import replay_pivot as pivot
from replay_pivot import JOINT, BASE, require

RH = JOINT + "RH."
NS = RH + "TraceClosure."
PROFILES = ["RHViews", "RHReadingFamily", "RHActiveLink", "RHViewsForward",
           "RHViewsFixed", "RHViewsProduct", "RHViewsBoundary", "RHViewsSelection"]
DIRECTIONAL = ["RHBareProjection", "RHDirectionalCross", "RHDirectionalForward",
           "RHDirectionalReverse", "RHDirectionalClosure", "RHDirectionalSelection"]
MODULES = ["RHContraction", "RHTraceRecurrence", "RHTraceSeries", "RHTraceDegree",
           "RHTraceMix", "RHTracePolynomial", "RHTraceNewton", "RHTraceLabels", "RHTraceCayley",
           "RHTraceOrder", "RHTraceCharacteristic", "RHTraceMinors", "RHTraceAlternating",
           "RHTraceSelection"]
SOURCES = [HERE / (s + ".lean") for s in MODULES]
PREVIOUS = ROOT / "verification/directional/kernel.json.gz"
GROUPS = ["matrix_newton", "characteristic", "principal_coefficient", "newton_minors", "first_four",
          "cayley_hamilton", "matrix_recurrence", "matrix_finite", "matrix_polynomial", "coeff_order",
          "trace_all", "trace_from_solution", "selected_traces", "closed_traces"]
INPUT = {"VisibleRows", "SameViews", "ReadThrough", "ActiveLink"}
HISTORICAL = [*pivot.HISTORY, pivot.SOURCE] + [
    ROOT / "profiles" / (s + ".lean") for s in PROFILES] + [
    ROOT / "directional" / (s + ".lean") for s in DIRECTIONAL]
SAVED = ROOT / "verification/trace-closure"
OUT = ROOT / ".build/trace-closure-replay"


def sources():
    names, files = {}, {}
    for path in SOURCES:
        raw = path.read_bytes()
        files[path.name] = hashlib.sha256(raw).hexdigest()
        text = raw.decode()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|classical|Classical|propext|sorryAx)\b",
                              text), "Unexpected source in " + path.name)
        require(re.findall("^namespace (.+)$", text, re.M) == [NS[:-1]], "Unexpected namespace")
        local = []
        for line, entry in enumerate(text.splitlines(), 1):
            declaration = re.match(r"^(def|abbrev|inductive|theorem) (\w+)", entry)
            if declaration:
                tag, short = declaration.groups()
                require(NS + short not in names, "Duplicate name")
                local.append(short)
                names[NS + short] = (path.name, line, "definition" if tag in ("def", "abbrev") else tag)
        require(re.findall(r"^#print axioms (\w+)$", text, re.M) == local, "Missing axiom report")
    def premise(text, label):
        return text.split("theorem " + label + " (given : ", 1)[1].split(") :\n", 1)[0]
    prior = (ROOT / "directional/RHDirectionalSelection.lean").read_text()
    require(premise(SOURCES[-1].read_text(), "selected_traces") ==
            premise(prior, "directional_select"), "Different inputs")
    return files, names


def previous():
    data = PREVIOUS.read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "6f9d87716d09a8fca69ae5b2c2f63df86c916ad172fcdeb782e59a9879a6f975", "Wrong prior ledger")
    return json.loads(gzip.decompress(data))


def replay(names):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n"
                 "import RHViewsBoundary\nimport RHViewsSelection\nimport RHDirectionalSelection\nimport RHTraceSelection\n")
    driver = driver.replace(pivot.TARGET, NS + "selected_traces").replace("selected_inverse", "selected_traces")
    require("selected_traces]?" in driver, "Missing corruption test")
    review = json.loads((ROOT / "verification/opposed/totals.json").read_text())["files"]
    review["checkpoint/RHBeforeSelection.lean"] = "fc928e4ad49d81d4dfbb63a83b268210970cb4501c2eeb7903d1d60d4b17aaab"
    review["trace-pivot/RHTracePivot.lean"] = json.loads(
        (ROOT / "verification/trace-pivot/inventory.json").read_text())["source_sha256"]
    pinned = json.loads((ROOT / "verification/profiles/totals.json").read_text())["source_sha256"]
    review.update({"profiles/" + file: sha for file, sha in pinned.items()})
    saved = json.loads((ROOT / "verification/directional/totals.json").read_text())["source_sha256"]
    review.update({"directional/" + file: sha for file, sha in saved.items()})
    for path in HISTORICAL:
        require(base.digest(path) == review[str(path.relative_to(ROOT))], "Changed " + path.name)
    for path in [ROOT / "Directions.lean", ROOT / "RHRepeatReading.lean",
                 ROOT / "axisread/RHAxisReadBoundary.lean", ROOT / "axisread/RHAxisReadMotion.lean",
                 ROOT / "normalize/RHNormalizeFour.lean", ROOT / "recovery/RHRecoveryTests.lean"]:
        built = base.BUILD / path.name
        tag = json.loads(built.with_suffix(".json").read_text())
        require(path.read_bytes() == built.read_bytes() and base.digest(built.with_suffix(".olean")) == tag[1],
                "Rebuild " + path.name)
    prior = [n for n, *_ in previous()[0]]
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            files = HISTORICAL + SOURCES
            for path in files:
                Path(path.name).write_bytes(path.read_bytes())
            Path("TraceClosureCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join(prior + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["TraceClosureCheck.lean"]]:
                result = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", *args])
                require(result == 0, "Failed " + args[-1])
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inventory(raw, files, names):
    rows, statements, groups, recursors, count = json.loads(raw)
    prior, old_statements, *_ = previous()
    data = {r[0]: r for r in rows}
    bind = {r[0]: r for r in statements}
    require(len(data) == len(rows) and len(bind) == count == len(statements), "Bad record count")
    require({n for n, kind, *_ in rows if kind == "theorem"} == bind.keys(), "Unrecorded proof")
    require(all(data.get(r[0]) == r for r in prior) and all(bind.get(r[0]) == r for r in old_statements),
            "Earlier statement or dependency changed")
    generated = data.keys() - {r[0] for r in prior} - names.keys()
    for n, kind, _, deps, types in rows:
        require(kind in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and not n.startswith(("Mathlib", "Drk", "Classical.")) and n != "sorryAx"
                and set(types) <= set(deps) <= data.keys(), "Bad dependency " + n)

    def closure(seeds):
        todo, seen = list(seeds), set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][3])
        return seen

    require([g[0] for g in groups] == GROUPS, "Missing isolated replay")
    audit = {}
    for key, size, proofs, extra in groups:
        part = closure([NS + key])
        require(len(part) == size and len(part & bind.keys()) == proofs, "Wrong group for " + key)
        audit[key] = part
    for key in GROUPS[:11]:
        short = {n.split(".")[-1] for n in audit[key]}
        forbidden = {"rax_solution", "hs_member", "hs_member_rule", "hs_member_write",
                     "selected_traces", "directional_select", "opposed_select", "trace_from_solution"}
        require(not short & forbidden, key + " invokes " + str(short & forbidden))
    require({NS + n for n in GROUPS[:10]} <= audit["trace_all"], "Missing matrix law")
    require({NS + "trace_from_solution", NS + "trace_all", RH + "directional_select",
             RH + "directional_recover", JOINT + "hs_member_rule"} <= audit["selected_traces"],
            "Missing table or recording theorem")
    require({NS + "selected_traces", RH + "directional_exists"} <= audit["closed_traces"],
            "Closed instance bypasses selection")
    require(not [a for a in bind[NS + "closed_traces"][1] if a[1]], "Conditional example")
    expected = {
        "matrix_newton": ["w", "all", "cover"],
        "characteristic": ["w", "all"],
        "principal_coefficient": ["w", "all", "nd"],
        "newton_minors": ["w", "all", "nd", "cover"],
        "first_four": ["w", "all", "nd", "cover"],
        "cayley_hamilton": ["w", "all", "cover", "ge"],
        "matrix_recurrence": ["w", "all", "nd", "cover", "ge"],
        "matrix_finite": ["w", "all", "nd", "cover", "first"],
        "matrix_polynomial": ["w", "all", "nd", "cover"],
        "coeff_order": ["w", "s", "t", "dr", "du", "cr", "cu"],
        "finite_matrix": ["w", "all", "nd", "cover"],
        "trace_all": ["w"], "trace_from_solution": ["sol"],
    }
    for key, premises in expected.items():
        require([a[0] for a in bind[NS + key][1] if a[1]] == premises,
                "Unexpected assumptions at " + key)
    require({NS + n for n in ["mark_count", "mark_trace", "fixed_trace", "mark_convolution"]}
            <= audit["matrix_newton"], "Missing proof of the trace equation")
    require(not {NS + n for n in ["matrix_newton", "trace_recurrence", "matrix_recurrence"]}
            & audit["cayley_hamilton"], "Circular matrix argument")
    hypotheses = bind[NS + "selected_traces"][1]
    require(hypotheses == bind[RH + "directional_select"][1], "Selection changed the input")
    require([a[0] for a in hypotheses if a[1]] == ["given"], "Unexpected input hypotheses")
    allowed = {"And", "Or", "Exists", "Iff", "Not", "Contact.A", "Concise.NativeIncidencePlane.Origin",
               RH + "ActiveLink", RH + "ReadThrough", RH + "SameViews"}
    require(set(hypotheses[-1][3]) == allowed, "Different return equation primitives")
    syntax = closure(hypotheses[-1][3])
    logical = {"And", "Or", "Exists", "Iff", "False", "Not", "True"}
    actual = {n for n in syntax if data[n][1] == "definition"} - logical
    require(actual == {RH + n for n in INPUT} | {"Contact.A", "Contact.Row", "Contact.Agree",
            "Concise.NativeIncidencePlane.Origin"}, "Unexpected definitions in input " + str(actual))
    entries = []
    for n, (path, line, kind) in names.items():
        require(data[n][1] == kind, "Declaration changed at " + n)
        entries.append(dict(file=path, line=line, name=n.removeprefix(NS), kind=kind,
                            statement=data[n][2], parameters=bind[n][1] if n in bind else [],
                            uses=[d.removeprefix(NS) for d in data[n][3] if d in names],
                            in_groups=[k for k, part in audit.items() if n in part]))
    report = dict(source_sha256=files, kernel_sha256=hashlib.sha256(raw).hexdigest(),
                  declarations=len(rows), extra_recursors=recursors, recorded_statements=count,
                  prior_statements=len(old_statements), source_counts=dict(Counter(r["kind"] for r in entries)),
                  additional_dependencies=sorted(n.removeprefix(NS) for n in generated),
                  input_definitions=sorted(n.removeprefix(RH) for n in actual),
                  groups={k: dict(declarations=d, theorems=n, extra_recursors=e) for k, d, n, e in groups})
    encode = lambda a: (json.dumps(a, ensure_ascii=False, indent=2) + "\n").encode()
    return {"totals.json": encode(report), "inventory.json": encode(entries)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="verify saved evidence without running Lean")
    parser.add_argument("--compare", action="store_true", help="compare the local kernel run to the saved one")
    args = parser.parse_args()
    files, names = sources()
    if args.inventory or args.compare:
        raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
        if args.compare:
            require(raw == gzip.decompress((OUT / "kernel.json.gz").read_bytes()), "Fresh replay differs")
        for name, data in inventory(raw, files, names).items():
            require(data == (SAVED / name).read_bytes(), "Stale " + name)
        print("Checked the complete historical inventory, directional input and proof dependencies.")
        return
    previous()
    raw = replay(names)
    require(sources() == (files, names), "Source changed during replay")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    for name, data in inventory(raw, files, names).items():
        (OUT / name).write_bytes(data)
    print("Checked", len(names), "source declarations. Results in", OUT)


if __name__ == "__main__":
    main()
