"""Freeze the conditional geometric-halving certificate, exact meaning, codes and membership evidence."""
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
    assert r["status"] in {"passed", "source-review-passed", "independent-audit-review-passed", "independent-source-review-passed", "strict-build-bindings-reviewed"}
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
assert summary["owned_count"] == summary["selected_routes"] == 56
assert summary["owned_theorems"] == 23 and summary["raw_code_owners"] == 11
assert summary["semantic_member_owners"] == 10
assert summary["raw_certificate_owners"] == 26 and summary["meaning_owners"] == 9
assert summary["same_execution_datum"] and summary["source_admission_retained"]
assert summary["anisotropy_antecedent_retained"] and summary["diagonal_nonzero_antecedent_retained"]
assert not summary["unconditional_native_halving_proved"]
assert not summary["unconditional_native_anisotropy_proved"]
assert not summary["unconditional_native_diagonal_nonzero_proved"]
assert not summary["calculus_changed"]
assert summary["axiom_distribution"] == {"[]": 44, "Classical.choice,Quot.sound,propext": 12}
assert summary["source_cohort_sha256"] == sha(D / "source-cohort.json")
assert not summary["primitive_existence_proved"] and not summary["scalar_field_reconstructed"]
assert summary["audit_result_sha256"] == sha(A / "result.json")
assert result["inputs_sha256"] == sha(A / "inputs.json")
assert result["all_bound_files_unchanged"] and result["import_sets_equal"]
assert result["sidecar_hashes_and_absences_unchanged"]
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"], p
for folder in [J / "membership-checkpoint", J / "halving-certificate/diagnostic-checkpoint"]:
    for name, h in read(folder / "manifest.json")["files"].items():
        assert sha(folder / name) == h, str(folder / name)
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
for name in ["build.py", "build_meaning.py", "build_member.py", "source-cohort.json", "freeze.py"]:
    copy(D / name, Path(name))
for folder in [D / "raw-build-1", D / "meaning-build-1",
               D / "code-build-1", D / "membership-build-1", A, D / "reviews", D / "freeze-history"]:
    for p in sorted(folder.rglob("*")):
        if p.is_file() and "__pycache__" not in p.parts:
            copy(p, p.relative_to(D))
for folder, modules in [
    (J / "halving-certificate", ["NativeJointHalvingGuardDiagnostic"]),
    (J / "operator-certificate", ["NativeJointOperatorCertificate"]),
    (J / "quarter-turn-certificate", ["NativeJointQuarterTurnCertificate", "NativeJointQuarterTurnMeaning"]),
    (J / "membership", ["NativeJointSectionInterpretation", "NativeJointMembership"])]:
    for module in modules:
        for ext in [".lean", ".olean"]:
            p = folder / (module + ext)
            copy(p, Path("imported-boundaries") / p.name)
for source, relative in [
    (J / "halving-certificate/diagnostic-checkpoint/manifest.json", "upstream-manifests/halving-guard-diagnostic.json"),
    (J / "membership-checkpoint/manifest.json", "upstream-manifests/arbitrary-membership.json"),
    (J / "membership-audit/context-sets.json", "upstream-manifests/historical-contexts.json")]:
    copy(source, Path(relative))
final = {**summary, "source_cohort_sha256": sha(D / "source-cohort.json"),
    "independent_reviews": {p.name: sha(p) for p in reviews},
    "scope_limit": "The native conditional anisotropy -> diagonal nonzero -> additive, doubling, commuting halving has an actual proof/code/member. Both geometric premises remain antecedents. Source admission, existing history and semantic interpretation are retained. No unconditional native H or proof of either geometric premise, no new inference rule and no complete field is claimed."}
(Q / "summary.json").write_text(json.dumps(final, indent=2) + "\n")
files = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob("*")) if p.is_file()}
manifest = {"status": "frozen-private-conditional-geometric-halving-code-membership", "files": files,
    "source_origins": origins, "modules": 4, "owned_count": 56, "owned_theorems": 23,
    "selected_routes": 56, "scope": summary["scope"], "main_written": False, "original_written": False}
(Q / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
assert all(sha(Q / p) == h for p, h in files.items())
print(json.dumps({"manifest": str(Q / "manifest.json"), "manifest_sha256": sha(Q / "manifest.json"),
    "summary_sha256": sha(Q / "summary.json"), "files": len(files)}))
