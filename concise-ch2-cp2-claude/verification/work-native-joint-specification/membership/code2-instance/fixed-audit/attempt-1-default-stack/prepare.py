"""Prepare a complete owned-declaration audit; this does not compile the target."""
from pathlib import Path
import hashlib, json

A = Path(__file__).resolve().parent
J = A.parents[1]
template = J / "membership-audit/Audit.lean"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
s = template.read_text()
s = s.replace("import NativeJointSpecificationMembership\n", "import NativeJointSpecificationSolutionMembership\n")
s = s.replace("NativeJointMembershipAudit", "NativeJointFixedMembershipAudit")
s = s.replace(str(J / "membership-audit"), str(A))
s = s.replace("#[ `NativeJointSectionInterpretation, `NativeJointMembership, `NativeJointSpecificationMembership ]",
    "#[ `NativeJointSpecificationSolutionMembership ]")
assert "`NativeJointSpecificationSolutionMembership ].contains" in s
assert not (A / "Audit.lean").exists()
(A / "Audit.lean").write_text(s)
(A / "collector-provenance.json").write_text(json.dumps({
    "template": str(template), "template_sha256": sha(template),
    "collector_sha256": sha(A / "Audit.lean"),
    "changes": ["Exact fixed-instance owner module and import.", "Collector namespace and output directory."],
    "scope": "Actual ownership inventory, complete TYPE/BODY/inductive graph and builtin/memo axiom comparison."
}, indent=2) + "\n")
