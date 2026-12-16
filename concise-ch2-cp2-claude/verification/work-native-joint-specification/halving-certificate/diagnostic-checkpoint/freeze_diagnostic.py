"""Freeze only the checked current-route diagnostic, without an existence claim."""
from pathlib import Path
import hashlib, json, shutil, sys

D = Path(__file__).resolve().parent
J = D.parent
R = J.parents[1]
A = D / "diagnostic-audit"
Q = D / "diagnostic-checkpoint"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert sys.argv[1:]
reviews, reviewed = [], set()
for name in sys.argv[1:]:
    p = (D / name).resolve()
    assert p.is_relative_to(D / "reviews")
    review = read(p)
    assert review["status"] in {"passed", "source-review-passed", "independent-audit-review-passed"}
    assert not review.get("unresolved", [])
    pins = review.get("reviewed_files", review.get("reviewed_sha256", {}))
    assert pins
    for source, h in pins.items():
        assert sha(Path(source)) == h, source
        reviewed.add(Path(source).resolve())
    reviews.append(p)
cohort = read(D / "source-cohort.json")
for module, row in cohort["modules"].items():
    for ext, field in [(".lean", "source_sha256"), (".olean", "artifact_sha256")]:
        p = D / (module + ext)
        assert sha(p) == row[field] and p.resolve() in reviewed
    assert sha(D / row["build"] / "result.json") == row["build_result_sha256"]
    assert sha(D / row["build"] / "inputs.json") == row["build_inputs_sha256"]
for name in ["result.json", "inputs.json", "summary.json", "routes.json", "full-graph.json",
             "owned-axioms.json", "import-sidecars.json", "check_routes.py"]:
    assert (A / name).resolve() in reviewed, name
summary, result = read(A / "summary.json"), read(A / "result.json")
assert summary["status"] == result["status"] == "passed"
assert summary["owned_count"] == summary["selected_routes"] == 25
assert summary["owned_theorems"] == 13 and summary["axiom_distribution"] == {"[]": 25}
for field in ["closed_halving_acceptance_proved", "closed_halving_member_proved",
              "literal_two_nonzero_native_proved", "universal_nonprovability_claimed",
              "new_inference_rule_added", "new_scalar_hypothesis_added_to_closed_target"]:
    assert summary[field] is False, field
assert summary["empty_guard_route_rejected"] and summary["explicit_guard_positive_control_accepted"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["inputs_sha256"] == sha(A / "inputs.json")
assert result["bound_sources_artifacts_unchanged"] and result["all_actual_import_artifacts_bound"]
assert result["all_import_sidecars_presence_and_hashes_unchanged"]
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"], p
assert not Q.exists()
Q.mkdir()
origins = {}
def copy(p, relative):
    dest = Q / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, dest)
    assert sha(p) == sha(dest)
    origins[str(relative)] = {"path": str(p), "sha256": sha(p)}
for module in cohort["modules"]:
    for ext in [".lean", ".olean", ".olean.private", ".olean.server", ".ilean", ".ir"]:
        p = D / (module + ext)
        if p.is_file():
            copy(p, Path(p.name))
for name in ["build.py", "source-cohort.json", "freeze_diagnostic.py"]:
    copy(D / name, Path(name))
for folder in [D / "diagnostic-build-1", A, D / "reviews"]:
    for p in sorted(folder.rglob("*")):
        if p.is_file() and "__pycache__" not in p.parts:
            copy(p, p.relative_to(D))
for name in read(D / "diagnostic-build-1/inputs.json")["files"]:
    p = Path(name)
    if p.is_relative_to(R) and not p.is_relative_to(D) and p.suffix in {".lean", ".olean", ".private", ".server"}:
        copy(p, Path("bound-local-imports") / p.relative_to(R))
final = {**summary, "source_cohort_sha256": sha(D / "source-cohort.json"),
    "independent_reviews": {p.name: sha(p) for p in reviews},
    "scope_limit": "Only current guarded-rational route rejection is established. No full halving"
        " proof is accepted and no halving member is supplied. Connecting literal-two nonzero evidence"
        " from the datum remains open; neither a new axiom nor a numeral rule has been introduced."}
(Q / "summary.json").write_text(json.dumps(final, indent=2) + "\n")
files = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-halving-guard-route-diagnostic", "files": files,
    "source_origins": origins, "modules": 1, "owned_count": 25, "owned_theorems": 13,
    "selected_routes": 25, "scope": summary["scope"], "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in files.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(files)}))
