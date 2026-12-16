"""Freeze the constructive actual-member to quotient-scalars bridge and evidence."""
from pathlib import Path
import hashlib, json, shutil, sys

D = Path(__file__).resolve().parent
J = D.parent
A = D / "audit"
Q = D / "checkpoint"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
reviews, reviewed = [], set()
assert sys.argv[1:]
for name in sys.argv[1:]:
    p = (D / name).resolve()
    assert p.is_relative_to(D / "reviews")
    r = read(p)
    assert r["status"] in {"passed", "source-review-passed", "independent-audit-review-passed"}
    assert not r.get("unresolved", [])
    pins = r.get("reviewed_files", r.get("reviewed_sha256", {}))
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
summary = read(A / "summary.json")
result = read(A / "result.json")
assert summary["status"] == result["status"] == "passed"
assert summary["owned_count"] == summary["selected_routes"] == 9
assert summary["owned_theorems"] == 7
assert summary["direct_choice_operation_absent"] and summary["actual_member_certificate_route_present"]
assert summary["point_group_ops_I_explicit"] and summary["source_admission_retained"]
assert not summary["native_scalar_word_ring_sentence_proved"] and not summary["scalar_field_reconstructed"]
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
for name in ["build.py", "source-cohort.json", "freeze.py"]:
    copy(D / name, Path(name))
for folder in [D / "conclusions-build-1", D / "bridge-build-1", A, D / "reviews"]:
    for p in sorted(folder.rglob("*")):
        if p.is_file() and "__pycache__" not in p.parts:
            copy(p, p.relative_to(D))
for folder, modules in [
    (J / "reflection-certificate", ["NativeJointReflectionMembership", "NativeJointReflectionMeaning"]),
    (J / "scalar-reconstruction", ["NativeJointOperatorScalarsCore", "NativeJointOperatorScalarsQuotient",
        "NativeJointOperatorScalarsMeaning", "NativeJointOperatorReflectionCore", "NativeJointOperatorReflectionQuotient"]),
    (J / "operator-cubic", ["NativeJointOperatorCubic"]),
    (J / "membership", ["NativeJointMembership"])]:
    for module in modules:
        for ext in [".lean", ".olean"]:
            p = folder / (module + ext)
            copy(p, Path("imported-boundaries") / p.name)
for folder in ["reflection-certificate", "scalar-reconstruction", "operator-cubic"]:
    copy(J / folder / "checkpoint/manifest.json", Path("upstream-manifests") / (folder + ".json"))
for source, relative in [
    (J / "membership-checkpoint/manifest.json", "upstream-manifests/arbitrary-membership.json"),
    (J / "membership-audit/context-sets.json", "upstream-manifests/historical-contexts.json")]:
    copy(source, Path(relative))
final = {**summary, "source_cohort_sha256": sha(D / "source-cohort.json"),
    "independent_reviews": {p.name: sha(p) for p in reviews},
    "scope_limit": "The actual member supplies J,K by existential elimination and those witnesses determine the"
        " quotient scalar carrier. Nontriviality, imaginary square/conjugation and compact cubic are derived"
        " there. Point-group ops/I and source-admission foundations remain explicit; native scalar-word"
        " ring sentences and a field construction remain separate. Semantic axioms include inherited choice;"
        " no choice operation selects the new witnesses."}
(Q / "summary.json").write_text(json.dumps(final, indent=2) + "\n")
files = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-actual-member-to-operator-scalars", "files": files,
    "source_origins": origins, "modules": 2, "owned_count": 9, "owned_theorems": 7,
    "selected_routes": 9, "scope": summary["scope"], "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in files.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(files)}))
