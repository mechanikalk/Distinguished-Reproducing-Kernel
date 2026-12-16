"""Freeze only the current Code3 fixed instance after an independent review.

Usage: python3 freeze_fixed.py REVIEW_JSON [ANOTHER_REVIEW_JSON ...]
Review files must live under this membership directory and bind their evidence.
"""
from pathlib import Path
import hashlib, json, shutil, sys

M = Path(__file__).resolve().parent
J = M.parent
A = M / "fixed-audit-code3-sidecars"
Q = M / "fixed-checkpoint"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert sys.argv[1:]
reviews = []
reviewed_paths = set()
for name in sys.argv[1:]:
    p = (M / name).resolve()
    assert p.is_relative_to(M)
    v = read(p)
    assert v["status"] in {"passed", "source-review-passed", "independent-audit-review-passed",
        "passed-independent-source-and-audit-review"}
    assert not v.get("unresolved", [])
    pins = v.get("reviewed_files", v.get("reviewed_sha256", {}))
    assert pins, "Review must bind the evidence it examined"
    for source, h in pins.items():
        assert sha(Path(source)) == h, source
        reviewed_paths.add(Path(source).resolve())
    reviews.append(p)
for p in [M / "NativeJointSpecificationSolutionMembership.lean",
          M / "NativeJointSpecificationSolutionMembership.olean",
          M / "fixed-build-3/result.json", A / "result.json", A / "inputs.json",
          A / "summary.json", A / "full-graph.json", A / "owned-axioms.json",
          A / "import-sidecars.json", A / "unchanged-code3-exports.json"]:
    assert p.resolve() in reviewed_paths, f"Independent review did not bind {p}"
summary = read(A / "summary.json")
result = read(A / "result.json")
assert summary["status"] == result["status"] == "passed"
assert summary["owned_count"] == summary["selected_routes"] == 9
assert summary["source_admission_retained"] and not summary["primitive_existence_proved"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["inputs_sha256"] == sha(A / "inputs.json")
assert result["bound_sources_artifacts_unchanged"] and result["all_actual_import_artifacts_bound"]
assert result["prior_and_actual_import_sets_equal"]
assert result["all_six_prior_collector_exports_byte_identical"]
assert result["all_import_sidecars_presence_and_hashes_unchanged"]
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"], p
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
cohort = read(M / "fixed-source-cohort.json")
assert cohort["accepted_code_build"] == "specification-code-3"
for module, row in cohort["modules"].items():
    source = M / (module + ".lean")
    assert sha(source) == row["source_sha256"]
    assert sha(source.with_suffix(".olean")) == row["artifact_sha256"]
    assert sha(M / row["build"] / "result.json") == row["build_result_sha256"]
history = M / "code2-instance"
for name, h in read(history / "manifest.json")["files"].items():
    assert sha(history / name) == h, name
assert not Q.exists()
Q.mkdir()
origins = {}
def copy(p, relative):
    dest = Q / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, dest)
    assert sha(p) == sha(dest)
    origins[str(relative)] = {"path": str(p), "sha256": sha(p)}
for name in ["NativeJointSpecificationSolutionMembership.lean", "NativeJointSpecificationSolutionMembership.olean",
             "build_fixed.py", "fixed-source-cohort.json", "fixed-code3-comparison.json", "freeze_fixed.py"]:
    copy(M / name, Path(name))
for folder in [M / "fixed-build-3", M / "fixed-audit-code3", A, history]:
    for p in sorted(folder.rglob("*")):
        if p.is_file():
            copy(p, p.relative_to(M))
for p in reviews:
    copy(p, Path("reviews") / p.name)
for p in sorted((M / "reviews").glob("*.py")):
    copy(p, Path("reviews") / p.name)
for module in ["NativeJointSectionInterpretation", "NativeJointMembership", "NativeJointSpecificationMembership"]:
    for ext in [".lean", ".olean"]:
        copy(M / (module + ext), Path("imported-arbitrary-boundary") / (module + ext))
for ext in [".lean", ".olean"]:
    copy(J / "joint-proof" / ("NativeJointSpecificationCode" + ext), Path("imported-code3") / ("NativeJointSpecificationCode" + ext))
for p in sorted((J / "joint-proof/specification-code-3").iterdir()):
    if p.is_file():
        copy(p, Path("imported-code3/build") / p.name)
for source, relative in [
    (J / "membership-checkpoint/manifest.json", "upstream-manifests/arbitrary-membership.json"),
    (J / "compositional-accepted/cohort.json", "upstream-manifests/compositional-accepted-cohort.json"),
    (J / "compositional-checker/source-cohort.json", "upstream-manifests/compositional-checker-cohort.json")]:
    copy(source, Path(relative))
final_summary = {**summary, "fixed_source_cohort_sha256": sha(M / "fixed-source-cohort.json"),
    "independent_reviews": {p.name: sha(p) for p in reviews},
    "accepted_code_build": "specification-code-3", "numeral_codes_materialized": False,
    "fixed_numeric_acceptance_route": "These wrappers use Code.code_accepted through the Boolean"
        " codec, whose closure contains Quot.sound and propext. All nine semantic membership"
        " closures contain Classical.choice, Quot.sound and propext.",
    "import_artifact_binding": "The fresh audit binds each actual primary artifact and all four"
        " adjacent .olean.private/.olean.server/.ilean/.ir sidecar locations, including absence."
        " All six collector exports are byte-identical to the prior Code3 audit.",
    "preserved_history": "Code2 strict success, initial import-path failure, default-stack audit failure,"
        " successful larger-stack audit, and exact Code3 comparison are retained separately.",
    "scope_limit": "The actual full sentence is a member conditional on original source admission."
        " Retained source history laws and real/complex/Lean foundations are not discharged."}
(Q / "summary.json").write_text(json.dumps(final_summary, indent=2) + "\n")
pins = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-fixed-joint-solution-membership", "files": pins,
    "source_origins": origins, "modules": 1, "owned_count": 9, "owned_theorems": 9,
    "selected_routes": 9, "scope": summary["scope"], "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in pins.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(pins)}))
