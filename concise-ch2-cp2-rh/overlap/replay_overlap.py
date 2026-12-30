"""Check projection, axis overlaps and the role of local incidence decisions."""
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
NS = RH
PROFILES = ["RHViews", "RHReadingFamily", "RHActiveLink", "RHViewsForward",
           "RHViewsFixed", "RHViewsProduct", "RHViewsBoundary", "RHViewsSelection"]
DIRECTIONAL = ["RHBareProjection", "RHDirectionalCross", "RHDirectionalForward",
           "RHDirectionalReverse", "RHDirectionalClosure", "RHDirectionalSelection"]
TRACES = ["RHContraction", "RHTraceRecurrence", "RHTraceSeries", "RHTraceDegree",
           "RHTraceMix", "RHTracePolynomial", "RHTraceNewton", "RHTraceLabels", "RHTraceCayley",
           "RHTraceOrder", "RHTraceCharacteristic", "RHTraceMinors", "RHTraceAlternating",
           "RHTraceSelection"]
LOCKS = ["RHLockOps", "RHLockBase", "RHLockDet", "RHLockForm", "RHLockMap",
           "RHLockRange", "RHLockProduct", "RHLockFour", "RHLockObstruction",
           "RHLockAxis", "RHLockThird", "RHLockCarrier", "RHLockUnique",
           "RHLockBridge", "RHLockLaws", "RHLockSelection"]
MODULES = ["RHProjectionPoint", "RHProjectionDifference", "RHOverlapColumn",
           "RHOverlapSupport", "RHOverlapPolar", "RHOverlapExchange", "RHOverlapRead",
           "RHOverlapEntry", "RHOverlapLocal", "RHOverlapDecision", "RHOverlapSelection"]
SOURCES = [HERE / (s + ".lean") for s in MODULES]
PREVIOUS = ROOT / "verification/determinant-lock/kernel.json.gz"
GROUPS = ["projection_point", "projection_iteration", "projection_cancel", "projection_common",
          "projection_opposite", "overlap_equal", "overlap_commute", "overlap_polar_units",
          "overlap_propagate", "overlap_unique", "overlap_decision", "overlap_not_impossible",
          "entry_consequences", "overlap_duality", "overlap_decide", "overlap_forward",
          "overlap_motion", "overlap_boundary", "overlap_same_tables", "overlap_exists",
          "overlap_select", "overlap_closed", "entry_criterion", "entry_closed"]
INPUT = {"VisibleRows", "SameViews", "ReadThrough", "ActiveLink"}
HISTORICAL = [*pivot.HISTORY, pivot.SOURCE] + [
    ROOT / "profiles" / (s + ".lean") for s in PROFILES] + [
    ROOT / "directional" / (s + ".lean") for s in DIRECTIONAL] + [
    ROOT / "trace-closure" / (s + ".lean") for s in TRACES] + [
    ROOT / "determinant-lock" / (s + ".lean") for s in LOCKS] + [ROOT / "checkpoint/RHMotionComparison.lean"]
SAVED = ROOT / "verification/overlap"
OUT = ROOT / ".build/overlap-replay"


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
            declaration = re.match(r"^(def|abbrev|inductive|structure|theorem) (\w+)", entry)
            if declaration:
                tag, short = declaration.groups()
                if tag == "structure":
                    tag = "inductive"
                require(NS + short not in names, "Duplicate name")
                local.append(short)
                names[NS + short] = (path.name, line, "definition" if tag in ("def", "abbrev") else tag)
        require(re.findall(r"^#print axioms (\w+)$", text, re.M) == local, "Missing axiom report")
    def premise(text, label):
        return text.split("theorem " + label + " (given : ", 1)[1].split(") :\n", 1)[0]
    require(all(kind == "theorem" for _, _, kind in names.values()), "New source definition")
    select = SOURCES[-1].read_text()
    require(premise(select, "overlap_select") == premise(select, "overlap_motion") ==
            premise((HERE / "RHOverlapLocal.lean").read_text(), "overlap_forward"), "Different inputs")
    require(premise(select.replace("(entries : ", "(given : "), "entry_criterion") ==
            premise(select.replace("(entries : ", "(given : "), "entry_consequences"), "Changed entry equations")
    return files, names


def previous():
    data = PREVIOUS.read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "efbc4442ee8deffa833b9923dd8ae8d305cda431536d5ab884401ee14569b4ee", "Wrong prior ledger")
    old, params, *_ = json.loads(gzip.decompress(data))
    chk = gzip.decompress((ROOT / "verification/motion-comparison/kernel.json.gz").read_bytes())
    require(hashlib.sha256(chk).hexdigest() ==
            "62824ceceae830110ab0a51b1ed5ddbd9019f85445eef2bf51dc4feda89139dd", "Changed comparison")
    theorem_rows, binders, *_ = json.loads(chk)
    def merge(left, right):
        by_name = {row[0]: row for row in left}
        for row in right:
            require(row[0] not in by_name or by_name[row[0]] == row, "Inconsistent historical ledgers")
            by_name[row[0]] = row
        return list(by_name.values())
    return merge(old, theorem_rows), merge(params, binders)


def replay(names):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n"
                 "import RHViewsBoundary\nimport RHViewsSelection\nimport RHDirectionalSelection\nimport RHTraceSelection\nimport RHLockSelection\nimport RHMotionComparison\nimport RHOverlapSelection\n")
    driver = driver.replace(pivot.TARGET, NS + "overlap_select").replace("selected_inverse", "overlap_select")
    require("overlap_select]?" in driver, "Missing corruption test")
    review = json.loads((ROOT / "verification/opposed/totals.json").read_text())["files"]
    review["checkpoint/RHBeforeSelection.lean"] = "fc928e4ad49d81d4dfbb63a83b268210970cb4501c2eeb7903d1d60d4b17aaab"
    review["trace-pivot/RHTracePivot.lean"] = json.loads(
        (ROOT / "verification/trace-pivot/inventory.json").read_text())["source_sha256"]
    pinned = json.loads((ROOT / "verification/profiles/totals.json").read_text())["source_sha256"]
    review.update({"profiles/" + file: sha for file, sha in pinned.items()})
    saved = json.loads((ROOT / "verification/directional/totals.json").read_text())["source_sha256"]
    review.update({"directional/" + file: sha for file, sha in saved.items()})
    traces = json.loads((ROOT / "verification/trace-closure/totals.json").read_text())["source_sha256"]
    review.update({"trace-closure/" + file: sha for file, sha in traces.items()})
    locks = json.loads((ROOT / "verification/determinant-lock/totals.json").read_text())["source_sha256"]
    review.update({"determinant-lock/" + file: sha for file, sha in locks.items()})
    review["checkpoint/RHMotionComparison.lean"] = "1a0c0fada91e8db204f38c7891ef620b3e3750539d7c091b7feb5c176e03b3d5"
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
            Path("OverlapCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join(prior + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["OverlapCheck.lean"]]:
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
    for key in GROUPS[:19]:
        short = {n.split(".")[-1] for n in audit[key]}
        forbidden = {"rax_solution", "hs_member", "hs_member_rule", "rw_marked", "overlap_select",
                     "directional_select", "opposed_select", "directional_recover", "before_selection_iff",
                     "overlap_recover", "entry_criterion", "directional_iff"}
        if key in GROUPS[:5]:
            forbidden |= {"SameViews", "ReadThrough", "VisibleRows", "ContactInput", "directional_forward"}
        if key in GROUPS[6:13]:
            forbidden |= {"overlap_axis_decide", "overlap_decide", "overlap_support", "overlap_units",
                          "overlap_upgrade", "overlap_axis_test", "overlap_unit_test", "overlap_read",
                          "directional_forward", "before_selection_at", "directional_motion"}
        require(not short & forbidden, key + " invokes " + str(short & forbidden))
    for key, labels in {
            "entry_consequences": ["overlap_commute", "overlap_polar_units", "overlap_propagate"],
            "overlap_decision": ["overlap_seed", "overlap_propagate"],
            "overlap_motion": ["overlap_forward", "overlap_expand", "overlap_axis_test",
                               "overlap_unit_test", "overlap_decide", "directional_motion"],
            "overlap_select": ["overlap_forward", "overlap_recover", "directional_select"],
            "entry_criterion": ["overlap_select", "directional_recover", "overlap_boundary"],
            "entry_closed": ["overlap_closed", "overlap_exists", "overlap_boundary"]}.items():
        require({NS + n for n in labels} <= audit[key], "Missing dependency at " + key)
    for key in ["overlap_exists", "overlap_closed", "entry_closed"]:
        require(not [a for a in bind[NS + key][1] if a[1]], "Conditional example " + key)
    for key in ["projection_point", "projection_iteration", "overlap_boundary"]:
        require([a[0] for a in bind[NS + key][1] if a[1]] == ["bare"], "Unexpected assumptions at " + key)
    hypotheses = bind[NS + "overlap_select"][1]
    require(hypotheses == bind[NS + "overlap_motion"][1] == bind[NS + "overlap_forward"][1],
            "Selection changed the input")
    require([a[0] for a in hypotheses if a[1]] == ["given"], "Unexpected input hypotheses")
    weak = bind[NS + "entry_consequences"][1]
    require(weak == bind[NS + "entry_criterion"][1] and
            [a[0] for a in weak if a[1]] == ["entries"], "Unexpected entry assumptions")
    allowed = {"And", "Or", "Exists", "Iff", "Not", "Contact.A", "Concise.NativeIncidencePlane.Origin",
               RH + "ActiveLink", RH + "ReadThrough", RH + "SameViews"}
    require(set(hypotheses[-1][3]) == allowed, "Different return equation primitives")
    require(set(weak[-1][3]) == allowed - {"Or", "Not"}, "New operator in the entry equations")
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
        print("Checked the complete historical inventory, both inputs and proof dependencies.")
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
