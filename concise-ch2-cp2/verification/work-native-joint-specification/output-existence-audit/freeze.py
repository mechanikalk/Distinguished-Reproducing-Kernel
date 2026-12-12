"""Freeze this component only after the independent audit-policy review."""
from pathlib import Path
import hashlib, json, shutil, sys

A = Path(__file__).resolve().parent
J = A.parent
Q = J / "output-existence-checkpoint"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
review_name, = sys.argv[1:]
peer = A / "reviews" / review_name
assert peer.parent == A / "reviews" and peer.is_file()
review = read(peer)
assert review["status"] == "passed" and review["unresolved"] == []
review_pins = review.get("reviewed_sha256", review.get("reviewed_files", {}))
assert review_pins
for p, h in review_pins.items():
    assert sha(Path(p)) == h, p
summary = read(A / "summary.json")
result = read(A / "result.json")
assert summary["status"] == "passed" and summary["owned_count"] == 32
assert summary["selected_routes"] == 18 and summary["all_raw_owners_empty_axioms"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["status"] == "passed" and result["exit_code"] == 0
assert result["inputs_sha256"] == sha(A / "inputs.json")
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "preparation.json")["source_origins"].values():
    assert sha(Path(row["path"])) == row["sha256"]
source_review = J / "elaboration/reviews/output-existence-source-review.json"
sr = read(source_review)
assert sr["status"] == "passed-independent-output-existence-source-review" and not sr["unresolved"]
for p, h in sr["reviewed_files"].items():
    assert sha(Path(p)) == h, p
source_helpers = [p for p in source_review.parent.glob("*.py") if sha(p) == sr["review_helper_sha256"]]
assert len(source_helpers) == 1
assert not Q.exists()
Q.mkdir()
origins = {}
def copy(source, relative):
    dest = Q / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, dest)
    assert sha(source) == sha(dest)
    origins[str(relative)] = {"path": str(source), "sha256": sha(source)}
for p in sorted(A.rglob("*")):
    if p.is_file():
        copy(p, Path("audit") / p.relative_to(A))
copy(source_review, Path("reviews/source-mathematical-scope-review.json"))
copy(source_helpers[0], Path("reviews") / source_helpers[0].name)
for path, name in [(J / "adjoint-certificates-audit/checkpoint/manifest.json", "adjoint-certificates.json"),
                   (J / "finite/checkpoint/manifest.json", "finite-rules.json")]:
    copy(path, Path("upstream-manifests") / name)
final_summary = {**summary,
    "independent_audit_review_sha256": sha(peer), "source_review_sha256": sha(source_review),
    "historical_pins": read(A / "historical-pin-status.json"),
    "preserved_preparation_failure": "First preparation expected an absent historical helper snapshot;"
        " no Lean run occurred. The corrected preparation recovered the exact still-matching pinned helper.",
    "foundational_limit": "An empty Lean axiom list for this certificate checks a conditional encoded"
        " statement. It does not derive the scalar interpretation, admission conditions or Lean's rules."}
(Q / "summary.json").write_text(json.dumps(final_summary, indent=2) + "\n")
pins = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-raw-output-existence", "files": pins,
    "source_origins": origins, "modules": 1, "owned_count": 32, "owned_theorems": 3,
    "selected_routes": 18, "scope": summary["scope"], "full_joint_acceptance_claimed": False,
    "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in pins.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(pins)}))
