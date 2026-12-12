"""Freeze the diagnostic after independent source and audit-policy review."""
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
assert sr["source_sha256"] == sha(D / "NativeJointRealScalarDiagnostic.lean")
assert sr["artifact_sha256"] == sha(D / "NativeJointRealScalarDiagnostic.olean")
assert sr["build_result_sha256"] == sha(D / "build-1/result.json")
v = read(peer)
assert v["status"] in {"passed", "audit-review-passed", "root-audit-review-passed"} and v.get("unresolved", []) == []
pins = v.get("reviewed_sha256", v.get("reviewed_files", {}))
assert pins
for name, h in pins.items():
    assert sha(Path(name)) == h, name
summary = read(A / "summary.json")
result = read(A / "result.json")
assert summary["status"] == result["status"] == "passed"
assert summary["owned_count"] == 28 and summary["selected_routes"] == 17
assert summary["all_owned_fixed_certificate_independent"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["inputs_sha256"] == sha(A / "inputs.json")
assert result["bound_sources_artifacts_unchanged"] and result["all_actual_import_artifacts_bound"]
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
cohort = read(D / "source-cohort.json")["modules"]["NativeJointRealScalarDiagnostic"]
source = D / "NativeJointRealScalarDiagnostic.lean"
assert sha(source) == cohort["source_sha256"]
assert sha(source.with_suffix(".olean")) == cohort["artifact_sha256"]
assert not Q.exists()
inputs = [p for p in D.rglob("*") if p.is_file()]
Q.mkdir()
origins = {}
def copy(p, relative):
    dest = Q / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, dest)
    assert sha(p) == sha(dest)
    origins[str(relative)] = {"path": str(p), "sha256": sha(p)}
for p in sorted(inputs):
    copy(p, p.relative_to(D))
for name in ["algebra/NativeJointScalarReflectionSemantics.lean",
             "algebra/NativeJointScalarReflectionSemantics.olean",
             "joint-proof/NativeJointSpecificationSoundness.lean",
             "joint-proof/NativeJointSpecificationSoundness.olean",
             "joint-proof/soundness-build-1/result.json",
             "joint-proof/soundness-build-1/inputs.json"]:
    copy(J / name, Path("imported-boundaries") / name)
final_summary = {**summary, "source_review_sha256": sha(source_review),
    "independent_audit_review_sha256": sha(peer),
    "fixed_whole_acceptance_used": False,
    "primitive_uniqueness_refuted": False,
    "future_complex_extension_ruled_out": False}
(Q / "summary.json").write_text(json.dumps(final_summary, indent=2) + "\n")
pins = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-real-scalar-interface-diagnostic", "files": pins,
    "source_origins": origins, "modules": 1, "owned_count": 28, "owned_theorems": 22,
    "public_source_theorems": 14, "selected_routes": 17, "scope": summary["scope"],
    "limits": summary["limits"], "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in pins.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(pins)}))
