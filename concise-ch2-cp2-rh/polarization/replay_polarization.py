"""Check the polarization proof, the axis restriction and the recovered solution."""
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
sys.path.insert(0, str(ROOT / "affine"))
import replay_affine as prior_run

MODULES = ["RHPolarRead", "RHPolarAxis", "RHPolarBridge", "RHPolarPair",
         "RHPolarCross", "RHPolarAction", "RHPolarDifference", "RHPolarReturn",
         "RHPolarLocal", "RHPolarSelection"]
SOURCES = [HERE / (s + ".lean") for s in MODULES]
PREVIOUS = prior_run.SAVED / "kernel.json.gz"
CALC = ["polar_adj", "polar_quiet", "polar_read", "polar_diagonal_hit",
         "polar_possible", "polar_norm", "polar_stable", "polar_agree_sum",
         "polar_axis_link", "polar_zero_axis", "polar_axis_sum", "polar_project",
         "polar_match", "polar_across", "polar_shared", "polar_transfer",
         "polar_first", "polar_represent", "polar_orthogonal", "polar_pair",
         "polar_second", "polar_cross", "polar_nonnull", "polar_column",
         "polar_actions", "polar_commuting", "polar_distinct", "polar_motion",
         "polar_fixed_zero", "polar_delta", "polar_compute", "polar_values",
         "polar_arithmetic", "polar_local", "polar_extend"]
RETURN = ["polar_forward", "polar_reverse", "polar_return_iff", "polar_unit_iff", "polar_local_iff"]
MOTION = ["polar_local_motion"]
SOLUTION = ["polar_recover", "polar_select", "polar_criterion", "polar_closed"]
GROUPS = CALC + RETURN + MOTION + SOLUTION + ["pencil_select"]
INPUT = prior_run.INPUT
HISTORICAL = prior_run.HISTORICAL + prior_run.SOURCES
SAVED = ROOT / "verification/polarization"
OUT = ROOT / ".build/polarization-replay"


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
    older = (ROOT / "pencil/RHPencilSelection.lean").read_text()
    directional = (ROOT / "directional/RHDirectionalSelection.lean").read_text()
    local = premise(directional, "directional_select").replace(
        "Q e e → ∃ T,", "Q e e → Contact.A Q e x → ∃ T,")
    require("Contact.A Q e x → ∃ T" in local and select.count(local) == 5 and
            all(premise(select, n) == local for n in ["polar_local_motion", "polar_select"]) and
            premise(SOURCES[-2].read_text(), "polar_local") == local, "Changed local equation")
    full = premise(older, "pencil_select")
    weak = premise(older.replace("(entries : ", "(given : "), "pencil_entry_laws")
    ret = SOURCES[-3].read_text()
    require(ret.count(weak) == 6 and ret.count(full) == 4, "Changed return equations")
    rows = "(∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t)"
    require(ret.count(rows) == 2 and ret.count(rows.replace("(∀", "(rows : ∀")) == 2,
            "Unexpected row condition")
    cubic = older.split("theorem pencil_select ", 1)[1]
    original = cubic.split(") :\n    (∃ e,", 1)[1].split("    hs_member C B", 1)[0]
    require(original in select, "Changed selected graphs or conclusions")
    require(ret.count("→\n    let value ") == 2 and
            ret.count("∀ e, Q e e →\n    let value ") == 2, "Expected quantifier over units")
    for key, end in [("add", "mul"), ("mul", "value"), ("value", "S")]:
        start = "let " + key + " "
        original = start + cubic.split(start, 1)[1].split("    let " + end + " ", 1)[0]
        for path in SOURCES:
            src = path.read_text()
            require(src.count(start) == src.count(original), "Changed " + key + " graph")
    require(set(names) == {NS + n for n in GROUPS[:-1]}, "Missing proof group")
    return files, names


def previous():
    data = PREVIOUS.read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "9785a93c52e1c6095527aae76edb6f432d80d2ebd00d3222ebbe13d1899d2983", "Wrong prior ledger")
    return json.loads(gzip.decompress(data))[:2]


def replay(names):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n"
                 "import RHViewsBoundary\nimport RHViewsSelection\nimport RHDirectionalSelection\nimport RHTraceSelection\nimport RHLockSelection\nimport RHMotionComparison\nimport RHOverlapSelection\nimport RHPencilSelection\nimport RHStableReturn\nimport RHAffineReturn\nimport RHPolarSelection\n")
    driver = driver.replace(pivot.TARGET, NS + "polar_compute").replace(
        "selected_inverse", "polar_compute")
    require("polar_compute]?" in driver, "Missing corruption test")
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
    hashes = json.loads((prior_run.SAVED / "totals.json").read_text())["source_sha256"]
    review.update({"affine/" + file: sha for file, sha in hashes.items()})
    hashes = json.loads((ROOT / "verification/stable/totals.json").read_text())["source_sha256"]
    review.update({"stable/" + file: sha for file, sha in hashes.items()})
    hashes = json.loads((ROOT / "verification/pencil/totals.json").read_text())["source_sha256"]
    review.update({"pencil/" + file: sha for file, sha in hashes.items()})
    hashes = json.loads((ROOT / "verification/overlap/totals.json").read_text())["source_sha256"]
    review.update({"overlap/" + file: sha for file, sha in hashes.items()})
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
            Path("PolarizationCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join(prior + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["PolarizationCheck.lean"]]:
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
    require(all(n.rsplit(".", 1)[0] in names and re.fullmatch(r"match_\d+", n.split(".")[-1]) and
                data[n][1] == "definition" for n in generated), "Unexpected auxiliary declaration")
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
    for key in CALC + RETURN + MOTION:
        short = {n.split(".")[-1] for n in audit[key]}
        forbidden = {"rax_solution", "hs_member", "hs_member_rule", "rw_marked", "overlap_select",
                     "directional_select", "opposed_select", "directional_recover", "before_selection_iff",
                     "overlap_recover", "entry_criterion", "directional_iff", "pencil_recover",
                     "pencil_select", "pencil_criterion", "pencil_measure", "polar_recover"}
        if key not in MOTION:
            forbidden |= {"PathTurn", "LocalStep", "TestAt", "directional_motion", "before_selection_at"}
        if key in CALC:
            forbidden |= set(RETURN + prior_run.LOCAL + prior_run.prior_run.LOCAL)
            forbidden |= {"pencil_all", "pencil_interpolate", "pencil_second", "pencil_reference",
                          "pencil_boundary", "pencil_support", "pencil_forward", "overlap_decision",
                          "overlap_support", "overlap_units", "overlap_boundary", "overlap_back"}
        if key in {"polar_first", "polar_pair"}:
            forbidden |= {"polar_second", "polar_cross"}
        if key in {"polar_local", "polar_diagonal_hit", "polar_possible"}:
            forbidden |= {"polar_compute", "polar_match", "polar_stable", "affine_exact", "pencil_axis"}
        if key == "polar_forward":
            forbidden |= {"affine_axis", "affine_reduction", "polar_reverse", "polar_local_iff"}
        require(not short & forbidden, key + " invokes " + str(short & forbidden))
    for key, labels in {
            "polar_norm": ["polar_diagonal_hit", "pencil_positive_value"],
            "polar_first": ["polar_shared", "polar_transfer", "polar_project", "affine_direction"],
            "polar_second": ["polar_pair", "polar_first", "polar_adj", "polar_possible"],
            "polar_cross": ["polar_second", "polar_norm", "affine_difference"],
            "polar_distinct": ["polar_nonnull", "pencil_square", "projection_opposite", "polar_actions"],
            "polar_compute": ["polar_cross", "polar_delta", "polar_distinct", "polar_match", "polar_motion",
                              "polar_commuting", "polar_possible", "affine_interchange", "affine_collinear"],
            "polar_values": ["polar_compute", "pencil_value_iff", "affine_value", "pencil_value_unique"],
            "polar_arithmetic": ["polar_values", "affine_all_units"],
            "polar_forward": ["polar_values", "stable_full_iff"],
            "polar_local": ["affine_status", "bare_active", "overlap_entry", "overlap_move"],
            "polar_local_motion": ["polar_local", "polar_forward", "pencil_motion"],
            "polar_local_iff": ["polar_local", "polar_return_iff", "polar_reverse", "polar_extend"],
            "polar_select": ["polar_local", "polar_forward", "pencil_select", "polar_recover", "polar_values"],
            "polar_criterion": ["polar_forward", "pencil_select", "pencil_recover", "polar_reverse"],
            "polar_closed": ["polar_select", "pencil_exists", "polar_local_iff"],
            "pencil_select": ["pencil_forward", "pencil_recover", "overlap_select"]}.items():
        require({NS + n for n in labels} <= audit[key], "Missing dependency at " + key)
    require(not [a for a in bind[NS + "polar_closed"][1] if a[1]], "Conditional example")
    hypotheses = bind[NS + "pencil_select"][1]
    require(hypotheses == bind[NS + "polar_reverse"][1]
            and [a[0] for a in hypotheses if a[1]] == ["given"], "Unexpected full assumptions")
    weak = bind[NS + "stable_entry_laws"][1]
    require(all(weak == bind[NS + n][1] for n in ("polar_unit_iff", "polar_criterion"))
            and [a[0] for a in weak if a[1]] == ["entries"], "Unexpected entry assumptions")
    # The quantifier over units in the result is also a pair of
    # outer binders in the kernel statement, immediately before let value.
    unit = [["e", False, "other", []], ["a", True, "other", []]]
    step = bind[NS + "polar_forward"][1]
    require(step[:-1] == weak and step[-1][0:2] == ["rows", True]
            and set(step[-1][3]) == {"Or", "Exists", "Not"}
            and step == bind[NS + "polar_extend"][1]
            and bind[NS + "polar_values"][1] == step + unit,
            "Expected exactly row inhabitation")
    require(bind[NS + "polar_arithmetic"][1] == bind[NS + "affine_arithmetic"][1] + unit,
            "Unexpected unit law")
    allowed = {"And", "Or", "Exists", "Iff", "Not", "Contact.A", "Concise.NativeIncidencePlane.Origin",
               RH + "ActiveLink", RH + "ReadThrough", RH + "SameViews"}
    require(set(hypotheses[-1][3]) == allowed | {"Contact.Row"}, "Different return primitives")
    require(set(weak[-1][3]) == allowed - {"Or", "Not"}, "New operator in the entry equations")
    local = bind[NS + "polar_local"][1]
    require(all(local == bind[NS + n][1] for n in ["polar_select", "polar_local_motion"]) and
            [a[0] for a in local if a[1]] == ["given"] and set(local[-1][3]) == allowed,
            "Unexpected local assumptions")
    syntax = closure(local[-1][3])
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
    # Outer proposition binders are hypotheses, even if a single binder
    # packages a conjunction. The text of the complete type is authoritative.
    def table(which):
        lines = ["declaration\tproposition_binders\tother_binders\ttype"]
        for full in sorted(which):
            args = bind[full][1]
            cols = [", ".join(a[0] for a in args if a[1] == proof) for proof in (True, False)]
            label = full if which is bind else full.removeprefix(NS)
            typ = " ".join(data[full][2].split())
            if which is not bind:
                typ = typ.replace(NS, "")
            lines.append("\t".join([label, *cols, typ]))
        return ("\n".join(lines) + "\n").encode()
    report["outer_proposition_binders"] = sum(a[1] for b in bind.values() for a in b[1])
    report["no_outer_proposition_binders"] = sum(not any(a[1] for a in b[1]) for b in bind.values())
    encode = lambda a: (json.dumps(a, ensure_ascii=False, indent=2) + "\n").encode()
    return {"totals.json": encode(report), "inventory.json": encode(entries),
            "hypotheses.tsv": table(names), "theorems.tsv.gz": gzip.compress(table(bind), mtime=0)}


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
        log = (SAVED / "replay.txt").read_text()
        for full in names:
            require(log.count("'" + full + "' does not depend on any axioms") == 1,
                    "Missing or duplicate axiom report for " + full)
        require("Corrupted polar_compute proof rejected" in log and "depends on axioms:" not in log,
                "Invalid kernel evidence")
        for name, data in inventory(raw, files, names).items():
            saved = (SAVED / name).read_bytes()
            if name.endswith(".gz"):
                require(gzip.decompress(data) == gzip.decompress(saved), "Stale " + name)
            else:
                require(data == saved, "Stale " + name)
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
