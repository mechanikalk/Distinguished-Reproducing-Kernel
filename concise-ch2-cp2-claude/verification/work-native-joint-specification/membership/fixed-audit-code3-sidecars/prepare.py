"""Preserve the Code3 collector exactly apart from its output directory."""
from pathlib import Path
import hashlib, json

A = Path(__file__).resolve().parent
P = A.parent / "fixed-audit-code3"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert read(P / "result.json")["status"] == "passed"
assert not (A / "Audit.lean").exists()
(A / "Audit.lean").write_text((P / "Audit.lean").read_text().replace(str(P), str(A)))
(A / "collector-provenance.json").write_text(json.dumps({
    "prior_collector": str(P / "Audit.lean"),
    "prior_collector_sha256": sha(P / "Audit.lean"),
    "collector_sha256": sha(A / "Audit.lean"),
    "changes": ["Output directory only. No collection or closure criterion changed."],
    "prior_audit_result_sha256": sha(P / "result.json"),
    "sidecar_plan": "Use the prior successful actual import set as the preflight inventory; require identical actual module set on fresh collection."
}, indent=2) + "\n")
