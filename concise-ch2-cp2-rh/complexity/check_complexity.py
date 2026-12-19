"""Check the complexity derivation with the original selection source and a locked premise."""
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
import premises
from check_exact_line import JOINT, NS, require, sha

SAVED = ROOT / "verification/complexity"
NEW = [HERE / (name + ".lean") for name in (
    "BranchContact", "BranchPin", "BranchNormal", "BranchFaces", "BranchCommon",
    "BranchCoordinates", "BranchThrough", "BranchMatch", "BranchScale",
    "BranchSquare", "BranchAlternatives", "BranchUnit", "BranchInterval",
    "BranchJoin", "BranchCount", "BranchDiagonal", "BranchFeedback", "BranchTables",
    "BranchMixed", "BranchComposition", "BranchGrowth", "BranchReturn")]
ENTRY, MODEL = NS + "complexity_return", NS + "complexity_model"
GROUPS = ["branch_entry", "branch_unique", "branch_pin", "branch_pin_unique",
          "branch_normal", "branch_faces", "branch_extend", "branch_common", "branch_axis",
          "branch_examples", "branch_through", "branch_match", "branch_level", "branch_identify",
          "branch_square", "branch_alternatives", "branch_unit",
          "branch_join", "branch_count", "branch_diagonal", "branch_feedback", "branch_tables",
          "branch_mixed", "branch_path", "branch_composition", "branch_growth", "complexity_return", "complexity_model"]
ROOTS = [MODEL, JOINT + "hs_member_write"]
# Reviewed complete kernel statements. This also catches conditions added
# inside a conclusion, after the three locked binder domains.
STATEMENTS = {
    ENTRY: "060477a8b75e8559795d3e5d2e31dd0e98d782917184841df72f9ce62c50dbd8",
    MODEL: "201b7800442e3c65aac1b5c427c484bcea04397263e0456c51f058117aaff405",
}


def files():
    return prior.inputs()[:-1] + NEW


def setup():
    lock.sources()
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Changed audit driver")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Changed predecessor proof data")
    sources = files()
    external = {m for p in sources for m in re.findall(r"^import (\w+)$", p.read_text(), re.M)}
    providers = {p.name: p for folder in ("axisread", "normalize", "recovery")
                 for p in (ROOT / folder).glob("*.lean")}
    for name in sorted(external - {p.stem for p in sources}):
        built = base.BUILD / (name + ".lean")
        tag = json.loads(built.with_suffix(".json").read_text())
        require(providers.get(built.name, ROOT / built.name).read_bytes() == built.read_bytes()
                and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + name)
    return base


def general_replay():
    """Replay the general result without importing the field witness into the general kernel."""
    roots = "`" + ENTRY
    return f"""
  let general ← collect src [{roots}]
  let (standalone, _) ← replay general
  for (n, _) in standalone.constants.toList do
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul].any (fun p => p.isPrefixOf n) ||
       n == `{MODEL} || n == `{NS}polar_closed then
      throwError s!"External construction in datum proof: {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""


def arithmetic_boundary(data):
    """Every path to Nat in the closed example must pass through polar_closed."""
    general = lock.closure(data, ENTRY)
    unrestricted = lock.closure(data, MODEL)
    anchor = NS + "polar_closed"
    todo, outside = [MODEL], set()
    while todo:
        n = todo.pop()
        if n == anchor or n in outside:
            continue
        outside.add(n)
        todo.extend(data[n][3])
    require("Nat" in unrestricted and "Nat" in lock.closure(data, anchor),
            "Review the changed basis for the closed example")
    require(not ({MODEL, anchor, "Nat"} & general) and "Nat" not in outside,
            "Nat bypassed the isolated field model")
    require(all(not n.startswith("Concise.FieldModel.") for n in general),
            "Field witness used by a general theorem")
    return {"general_declarations": len(general),
            "general_theorems": sum(data[n][1] == "theorem" for n in general),
            "closed_nat_namespace": sum(n.split(".")[0] == "Nat" for n in unrestricted),
            "model_entry": anchor}


def driver(stage):
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import BranchReturn")
    script = script.replace(".hs_response_exists]?", ".RH.complexity_return]?").replace(
        "Corrupted existence proof", "Corrupted complexity_return proof").replace(
        "Missing constructed solution", "Missing complexity_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    # Print the complete conclusions of both entry points. Keep the
    # locked selection's original rendering for bytewise comparisons.
    printer = "opt.setBool `pp.proofs true"
    require(script.count(printer) == 1, "Check statement printer")
    script = script.replace(printer, f"""
        let opt := opt.setBool `pp.proofs true
        if n == `{ENTRY} || n == `{MODEL} then
          (opt.setBool `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)
        else opt""")
    target = stage / "SectorCheck.lean"
    target.write_text(script.replace(marker, general_replay() + marker + lock.kernel_probe([ENTRY])))
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(k + " " + NS + k for k in GROUPS))
    return target


def replay():
    base = setup()
    sources = files()
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "source files", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        check = driver(stage)
        cwd = Path.cwd()
        old = os.environ.get("LEAN_PATH")
        fd = base.guard.exclusive(base.guard.LOCK)
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for p in [*sources, check]:
                print("Checking", p.name, flush=True)
                args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
                require(base.guard.supervise(base.guard.command(str(base.LEAN), args), fd) == 0,
                        "Failed " + p.name)
            return (stage / "audit.json").read_bytes()
        finally:
            os.close(fd)
            os.chdir(cwd)
            if old is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = old


def local_names():
    require(set(NEW) == set(HERE.glob("*.lean")), "Incomplete source list")
    names = {}
    approved = {"RHPolarSelection"}
    for p in NEW:
        text = p.read_text()
        lock.local_header(text, approved)
        approved.add(p.stem)
        require(not re.search(r"\b(?:axiom|sorry|admit|unsafe|opaque|class|instance|structure|"
                              r"inductive|abbrev|partial|macro|syntax|Classical|Nat)\b",
                              text), "Review source " + p.name)
        declarations = re.findall(r"^(def|theorem) (\w+)", text, re.M)
        require([n for _, n in declarations] == re.findall(r"^#print axioms (\w+)$", text, re.M),
                "Incomplete axiom reports in " + p.name)
        for kind, name in declarations:
            require(name not in names, "Duplicate " + name)
            require(kind == "theorem", "Only theorems are expected here")
            names[name] = kind
    return names


def validate(data, args, names):
    lock.validate(data, args, [ENTRY])
    lock.no_new_foundation(data, [ENTRY])
    require(args[MODEL] == [], "The example has a new premise")
    for key, digest in STATEMENTS.items():
        require(sha(data[key][2].encode()) == digest, "Changed conclusion of " + key)
    model = lock.closure(data, MODEL)
    require({ENTRY, NS + "polar_recover", NS + "polar_closed"} <= model,
            "The example must instantiate the datum derivation")
    general = lock.closure(data, ENTRY)
    for n, kind in names.items():
        key = NS + n
        require(key in (model if key == MODEL else general) and data[key][1] == kind,
                "Unreachable or mistyped " + n)
        require("⋯" not in data[key][2], "Abbreviated local statement " + n)
    extra = general - lock.closure(data, lock.ANCHOR)
    # No new primitives, inductive types, external libraries or solver facts.
    allowed = set(names) - {"complexity_model"}
    require(extra == {NS + name for name in allowed}, "Unlisted selection dependency")
    require(set.union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(),
            "Unexpected declaration outside the tree")
    # Check the direct sources of the comparison, projection and witness.
    for target, required in {
        "branch_unique": {"rd_common", "branch_cases"},
        "branch_pin": {"hs_ray_split", "branch_difference"},
        "branch_pin_unique": {"hs_probe_identify"},
        "branch_normal": {"ap_divide", "am_cancel", "ah_anisotropic", "branch_entry"},
        "branch_common": {"branch_pin", "branch_pin_unique", "branch_normal", "branch_extend"},
        "branch_faces": {"au_pair", "hs_face_order"},
        "branch_through": {"views_inverse", "views_product", "branch_row"},
        "branch_match": {"branch_second", "branch_pin", "branch_normal", "branch_unique", "branch_row"},
        "branch_second": {"frame_complete"},
        "branch_scale": {"views_paired", "am_of", "branch_row"},
        "branch_level": {"branch_scale", "ap_linear", "am_cancel"},
        "branch_identify": {"branch_level", "ap_unique"},
        "branch_square": {"branch_twice", "ap_sep"},
        "branch_other": {"rr_square_product", "views_table"},
        "branch_alternatives": {"branch_empty", "branch_square", "branch_other", "rr_square_split"},
        "branch_unit": {"branch_twice", "branch_square", "branch_compact", "rr_square_split"},
        "branch_join": {"branch_cut", "branch_lower", "branch_shift", "branch_add"},
        "branch_partition": {"rr_root", "branch_other", "rr_square_split", "rpow_congr", "rpow_add_iff"},
        "branch_count": {"branch_join", "branch_partition", "branch_first", "rpow_induct", "ad_right"},
        "branch_diag_square": {"aq_norm", "ap_unique"},
        "branch_diag_step": {"branch_diag_square", "ro_proper", "ro_diag", "rr_square_split"},
        "branch_diagonal": {"branch_diag_step", "rpow_induct", "rpow_add_iff"},
        "branch_self": {"branch_diagonal", "branch_entry", "rc_induct"},
        "branch_realize": {"ra_axis", "views_table", "rpow_cases"},
        "branch_local": {"branch_product", "branch_square", "views_through", "branch_empty"},
        "branch_feedback": {"branch_product", "branch_local", "rpow_product", "rpow_add_iff"},
        "branch_tables": {"branch_realize", "branch_count", "branch_same_scale"},
        "branch_path": {"branch_lift", "branch_feedback", "views_table", "rpow_induct", "branch_add"},
        "branch_growth": {"branch_path", "branch_tables", "branch_self", "branch_feedback", "branch_diagonal", "rpow_total"},
        "branch_lift": {"branch_local", "branch_same_scale", "branch_identify"},
        "branch_mixed": {"branch_product", "branch_compact", "rr_square_split", "am_cancel", "ad_right"},
        "branch_obstruction": {"views_self", "views_through"},
        "branch_composition": {"branch_obstruction", "branch_lift", "branch_alternatives", "branch_mixed"},
        "complexity_return": {"branch_growth", "branch_composition", "branch_identify", "branch_alternatives", "branch_unit",
                              "polar_select", "branch_through", "branch_match",
                              "branch_level", "branch_faces",
                              "branch_common", "branch_examples", "branch_axis", "hs_member_rule"},
    }.items():
        row = data[NS + target]
        proof = {n.rsplit(".", 1)[-1] for n in set(row[3]) - set(row[4])}
        require(required <= proof, "Check proof of " + target + ": " + str(sorted(required - proof)))
    path = lock.closure(data, NS + "branch_path")
    forbidden = {"branch_join", "branch_cut", "branch_partition", "branch_count",
                 "branch_alternatives", "branch_other", "branch_tables", "branch_realize"}
    require(not path.intersection(NS + k for k in forbidden),
            "Witness construction depends on the enumeration or the second sign")
    return arithmetic_boundary(data)


def inherited_host(data, names):
    """Report each inherited external declaration and its direct local consumers."""
    anchor = lock.closure(data, lock.ANCHOR)
    return {n: sorted(k for k in names if k != "complexity_model" and n in data[NS + k][3])
            for n in sorted(anchor) if not n.startswith(("Concise.", "Contact."))
            and ".Concise." not in n}


def inventory(raw):
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing record")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    names = local_names()
    boundary = validate(data, args, names)
    require([g[0] for g in groups] == GROUPS, "Different replay groups")
    for k, size, proofs, _ in groups:
        scope = lock.closure(data, NS + k)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong group " + k)
    report = premises.render(data, args, NS, ENTRY, MODEL, names)
    summary = {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
               "recorded_theorems": count, "groups": groups, "boundary": boundary,
               "selection_extension": sorted(set(names) - {"complexity_model"}),
               "inherited_host": inherited_host(data, names),
               "local_theorems": sum(k == "theorem" for k in names.values()),
               "local_definitions": sum(k == "definition" for k in names.values()),
               "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [prior.PATCH, *files()]}}
    return summary, report


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use [--replay]")
    saved = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary, report = inventory(saved)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed inventory or source")
    require(report == (SAVED / "premises.md").read_text(), "Stale premise inventory")
    print("Checked", summary["recorded_theorems"], "statements including",
          summary["local_theorems"], "local theorems. The model is closed.")
    if "--replay" in sys.argv:
        require(replay() == saved, "Fresh replay differs from the ledger")
        print("Fresh replay matches the saved proof inventory.")
