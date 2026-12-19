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
    "SectorTree", "SectorVerifier", "SectorDepth", "SectorGraphLaw", "SectorChoice",
    "SectorDecision", "SectorScale", "SectorFamilies", "SectorColumns", "SectorProjection",
    "SectorSwitch", "SectorReturn")]
ENTRY, MODEL = NS + "complexity_return", NS + "complexity_model"
GROUPS = ["sector_prune", "sector_exact", "sector_choice", "sector_exists", "sector_scale",
          "sector_classes", "sector_example", "sector_column_cost", "sector_words",
          "sector_switch_cover", "sector_switch_escape", "complexity_return", "complexity_model"]
ROOTS = [MODEL, JOINT + "hs_member_write"]
# Reviewed complete kernel statements. This also catches conditions added
# inside a conclusion, after the three locked binder domains.
STATEMENTS = {
    ENTRY: "cd7ee90e19807c7791f670000a8721ee29976f2438423fbe93b468739ced26ca",
    MODEL: "f235676b3e4a32e67d4cfdf3bcadf8ab86eb33507f308e53d28b6712f7c0a056",
}
COUNTS = {"count_one", "count_move", "count_mul", "count_add"}
MATCHERS = {"sector_words.match_1", "sector_words.match_2", "sector_column_cost.match_1",
            "sector_classes.match_1", "complexity_return.match_1", "complexity_return.match_2"}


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
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import SectorReturn")
    script = script.replace(".hs_response_exists]?", ".RH.complexity_return]?").replace(
        "Corrupted existence proof", "Corrupted complexity_return proof").replace(
        "Missing constructed solution", "Missing complexity_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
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
    for p in NEW:
        text = p.read_text()
        declarations = re.findall(r"^(def|theorem) (\w+)", text, re.M)
        require([n for _, n in declarations] == re.findall(r"^#print axioms (\w+)$", text, re.M),
                "Incomplete axiom reports in " + p.name)
        for kind, name in declarations:
            require(name not in names, "Duplicate " + name)
            names[name] = "definition" if kind == "def" else kind
    return names


def validate(data, args, names):
    lock.validate(data, args, [ENTRY])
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
    extra = general - lock.closure(data, lock.ANCHOR)
    # No new primitives, inductive types, external libraries or solver facts.
    allowed = (set(names) | COUNTS | MATCHERS) - {"complexity_model"}
    require(extra == {NS + name for name in allowed}, "New foundation or unlisted dependency")
    require(sha((ROOT / "RHWhole.lean").read_bytes()) ==
            "0c167f04f4e8d52b619da22eba80b1d7f88e9cfed3187b3f87df2dff86a7176c",
            "Count source changed")
    require(set.union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(),
            "Unexpected declaration outside the tree")
    for target, required, excluded in [
        ("SectorTree", {"rc_count", "IntrinsicSum", "SectorHit"}, {"SectorFind", "SectorTest"}),
        ("SectorPoly", {"rc_count", "IntrinsicSum", "am_mul"}, {"SectorTree", "SectorLow"}),
        ("SectorGraph", {"SectorBit"}, {"SectorHit", "SectorTree", "SectorFind", "SectorTest"}),
        ("SectorP", {"SectorLow", "SectorFind"}, {"SectorNP₁", "SectorTest", "SectorGraphLow"}),
        ("SectorNP₁", {"SectorLow", "SectorTest"}, {"SectorP", "SectorFind", "SectorGraph"}),
        ("SectorSelect", {"SectorFind"}, {"SectorTest"}),
        ("SectorColumns", {"IntrinsicSum"}, {"SectorFind", "SectorWordTest", "SectorP", "SectorLow"}),
        ("SectorWordNP", {"SectorPoly", "SectorWordTest", "SectorColumns"}, {"SectorP", "SectorFind"}),
        ("sector_words", {"sector_column_cost", "sector_word_slice", "sector_word_lift", "sector_union"},
         {"sector_classes", "sector_choice", "sector_switch_cover"}),
        ("sector_exact", {"sector_prune", "sector_opposite", "sector_compile"}, {"sector_classes"}),
        ("sector_classes", {"sector_exists", "sector_certify", "sector_project"}, {"sector_example"}),
        ("sector_choice", {"sector_fibre", "sector_slice", "sector_decide"}, {"SectorGraph"}),
    ]:
        deps = {n.rsplit(".", 1)[-1] for n in lock.closure(data, NS + target)}
        require(required <= deps and not excluded & deps, "Check dependencies of " + target)
    return arithmetic_boundary(data)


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
               "selection_extension": sorted(COUNTS | MATCHERS),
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
