"""Check the affine geometry, additive group and remaining projection test."""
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
sys.path.insert(0, str(ROOT / "stable"))
import replay_stable as prior_run

MODULES = ["RHAffineCut", "RHAffineLines", "RHAffineLift", "RHAffineExchange",
         "RHAffineSum", "RHAffineScale", "RHAffineCover", "RHAffineGroup",
         "RHAffineMeasure", "RHAffineReturn"]
SOURCES = [HERE / (s + ".lean") for s in MODULES]
PREVIOUS = prior_run.SAVED / "kernel.json.gz"
EARLY = ["affine_sym", "affine_chain", "affine_flip", "affine_gap",
         "affine_active", "affine_separate", "affine_cut", "affine_box",
         "affine_swap", "affine_line", "affine_other", "affine_rename",
         "affine_diagonals", "affine_outside", "affine_fan", "affine_lift",
         "affine_collinear", "affine_exchange", "affine_exchange_live", "affine_end",
         "affine_subtract", "affine_shift", "affine_square", "affine_read",
         "affine_origin", "affine_possible", "affine_sum", "affine_associate",
         "affine_motion_read", "affine_motion_row", "affine_motion_zero", "affine_motion_images",
         "affine_motion_link", "affine_distribute", "affine_cover_difference", "affine_cover_all",
         "affine_status", "affine_blank", "affine_factor", "affine_value",
         "affine_projection_unique", "affine_entry_laws", "affine_all_units"]
GROUP = ["affine_cover", "affine_difference", "affine_exact", "affine_interchange",
         "affine_commute", "affine_balance", "affine_total", "affine_associative",
         "affine_direction", "affine_agree", "affine_contact", "affine_arithmetic"]
LOCAL = ["affine_axis", "affine_reduction", "affine_full_group"]
GROUPS = EARLY + GROUP + LOCAL + ["affine_closed", "pencil_select"]
INPUT = prior_run.INPUT
HISTORICAL = prior_run.HISTORICAL + prior_run.SOURCES
SAVED = ROOT / "verification/affine"
OUT = ROOT / ".build/affine-replay"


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
    older = prior_run.prior_run.SOURCES[-1].read_text()
    full = premise(older, "pencil_select")
    weak = premise(older.replace("(entries : ", "(given : "), "pencil_entry_laws")
    require(full == premise(select, "affine_full_group") and select.count(full) == 2, "Changed full input")
    require(all(weak == premise(select.replace("(entries : ", "(given : "), name)
                for name in ["affine_entry_laws", "affine_all_units", "affine_arithmetic", "affine_reduction"])
            and select.count(weak) == 5, "Changed weaker input")
    cubic = older.split("theorem pencil_select ", 1)[1]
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
            "720d2339eab5d847d6e902960fb310ebac42f2415d8e30e10a9574722a1e25b1", "Wrong prior ledger")
    return json.loads(gzip.decompress(data))[:2]


def replay(names):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n"
                 "import RHViewsBoundary\nimport RHViewsSelection\nimport RHDirectionalSelection\nimport RHTraceSelection\nimport RHLockSelection\nimport RHMotionComparison\nimport RHOverlapSelection\nimport RHPencilSelection\nimport RHStableReturn\nimport RHAffineReturn\n")
    driver = driver.replace(pivot.TARGET, NS + "affine_exchange").replace(
        "selected_inverse", "affine_exchange")
    require("affine_exchange]?" in driver, "Missing corruption test")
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
            Path("AffineCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join(prior + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in GROUPS))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["AffineCheck.lean"]]:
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
    for key in EARLY + GROUP + LOCAL:
        short = {n.split(".")[-1] for n in audit[key]}
        forbidden = {"rax_solution", "hs_member", "hs_member_rule", "rw_marked", "overlap_select",
                     "directional_select", "opposed_select", "directional_recover", "before_selection_iff",
                     "overlap_recover", "entry_criterion", "directional_iff", "pencil_recover",
                     "pencil_select", "pencil_criterion", "pencil_measure"}
        forbidden |= {"PathTurn", "LocalStep", "TestAt", "directional_motion", "before_selection_at"}
        if key in EARLY + GROUP:
            forbidden |= set(LOCAL + prior_run.LOCAL) | {"pencil_all", "pencil_interpolate", "pencil_second",
                         "pencil_reference", "pencil_boundary", "pencil_support", "pencil_forward",
                         "overlap_decision", "overlap_support", "overlap_units", "overlap_boundary"}
        if key in EARLY:
            forbidden |= set(GROUP) | {"pencil_axis", "pencil_separate", "pencil_agreement",
                         "overlap_axis_decide", "overlap_decide", "overlap_axis_compare",
                         "overlap_unit_test", "pencil_agreement_all", "overlap_polar"}
        if key in {"affine_motion_link", "affine_motion_images", "affine_cover_difference"}:
            forbidden |= {"SameViews", "ReadThrough"}
        require(not short & forbidden, key + " invokes " + str(short & forbidden))
    for key, labels in {
            "affine_exchange": ["affine_collinear", "affine_fan", "affine_lift", "affine_cut",
                                "affine_swap", "stable_sides", "affine_diagonals", "affine_rename"],
            "affine_entry_laws": ["affine_possible", "affine_sum", "affine_associate", "affine_square",
                                  "affine_exchange", "affine_distribute", "affine_motion_images"],
            "affine_status": ["affine_cover_all", "affine_cover_difference", "projection_opposite", "affine_end"],
            "affine_arithmetic": ["affine_status", "affine_factor", "affine_total", "affine_associative",
                                  "affine_direction", "affine_contact", "affine_interchange", "affine_exact"],
            "affine_full_group": ["affine_arithmetic", "affine_axis", "stable_full_read"],
            "affine_reduction": ["stable_full_iff", "affine_axis", "affine_factor"],
            "affine_closed": ["affine_reduction", "affine_full_group", "pencil_closed", "pencil_recover"],
            "pencil_select": ["pencil_forward", "pencil_recover", "overlap_select"]}.items():
        require({NS + n for n in labels} <= audit[key], "Missing dependency at " + key)
    require(not [a for a in bind[NS + "affine_closed"][1] if a[1]], "Conditional example")
    hypotheses = bind[NS + "pencil_select"][1]
    require(hypotheses == bind[NS + "affine_full_group"][1]
            and [a[0] for a in hypotheses if a[1]] == ["given"], "Unexpected full assumptions")
    weak = bind[NS + "stable_entry_laws"][1]
    require(all(weak == bind[NS + n][1] for n in ("affine_entry_laws", "affine_all_units", "affine_reduction"))
            and [a[0] for a in weak if a[1]] == ["entries"], "Unexpected entry assumptions")
    step = bind[NS + "affine_arithmetic"][1]
    require(step[:-1] == weak and step[-1][1], "Expected one explicit unit law")
    allowed = {"And", "Or", "Exists", "Iff", "Not", "Contact.A", "Concise.NativeIncidencePlane.Origin",
               RH + "ActiveLink", RH + "ReadThrough", RH + "SameViews"}
    require(set(hypotheses[-1][3]) == allowed | {"Contact.Row"}, "Different return primitives")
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
        require("Corrupted affine_exchange proof rejected" in log and "depends on axioms:" not in log,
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
