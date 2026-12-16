from pathlib import Path
import hashlib, json, shutil, sys

D = Path(__file__).resolve().parent
J = D.parent
A = D / "audit"
Q = D / "checkpoint"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
peer_name, = sys.argv[1:]
peer = D / "reviews" / peer_name
assert peer.parent == D / "reviews"
source_review = D / "reviews/root-source-review.json"
sr = read(source_review)
assert sr["status"] == "source-review-passed"
cohort = read(D / "source-cohort.json")["modules"]
for module, row in cohort.items():
    source = D / (module + ".lean")
    artifact = source.with_suffix(".olean")
    result = D / row["build"] / "result.json"
    assert sha(source) == row["source_sha256"] == sr["sources"][source.name]
    assert sha(artifact) == row["artifact_sha256"] == sr["strict_builds"][module]["artifact_sha256"]
    assert sha(result) == row["build_result_sha256"] == sr["strict_builds"][module]["result_sha256"]
    br = read(result)
    assert br["exit_code"] == 0 and br["bound_inputs_unchanged"]
    assert br["inputs_sha256"] == sha(result.parent / "inputs.json")
pr = read(peer)
assert pr["status"] in {"independent-audit-review-passed", "passed"} and not pr.get("unresolved", [])
pins = pr.get("reviewed_files", pr.get("reviewed_sha256", {}))
assert pins
for p, h in pins.items():
    assert sha(Path(p)) == h, p
summary = read(A / "summary.json")
result = read(A / "result.json")
assert summary["status"] == result["status"] == "passed"
assert summary["owned_count"] == 36 and summary["selected_routes"] == 18
assert summary["all_raw_owners_empty_axioms"] and summary["arbitrary_accepted_boundaries_fixed_independent"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["inputs_sha256"] == sha(A / "inputs.json")
assert result["bound_sources_artifacts_unchanged"] and result["all_actual_import_artifacts_bound"]
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
assert not Q.exists()
files = [p for p in D.rglob("*") if p.is_file()]
Q.mkdir()
origins = {}
def copy(p, relative):
    dest = Q / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, dest)
    assert sha(p) == sha(dest)
    origins[str(relative)] = {"path": str(p), "sha256": sha(p)}
for p in sorted(files):
    copy(p, p.relative_to(D))
for name in ["certificates/NativeJointCompanionCertificate.lean", "certificates/NativeJointCompanionCertificate.olean",
             "certificates/NativeJointAdjointCertificateMeaning.lean", "certificates/NativeJointAdjointCertificateMeaning.olean",
             "algebra/NativeJointScalarReflectionSemantics.lean", "algebra/NativeJointScalarReflectionSemantics.olean"]:
    copy(J / name, Path("imported-boundaries") / name)
final_summary = {**summary, "source_review_sha256": sha(source_review),
    "independent_audit_review_sha256": sha(peer)}
(Q / "summary.json").write_text(json.dumps(final_summary, indent=2) + "\n")
pins = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-raw-quarter-turn-certificates", "files": pins,
    "source_origins": origins, "modules": 2, "owned_count": 36, "owned_theorems": 12,
    "selected_routes": 18, "scope": summary["scope"], "limits": summary["limits"],
    "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in pins.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(pins)}))
