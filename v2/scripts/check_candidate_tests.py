#!/usr/bin/env python3
"""Validate the scoped candidate-test ledger and its registered Lean evidence.

This checks provenance and reporting consistency, not new mathematical facts.
`make candidate-tests` first runs Lean and the axiom audit. An exclusion uses
one contradictory conjunction; component passes never override that verdict.
"""
import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "papers/no-free-parameters/verification/candidate-tests.json"
SUMMARY = ROOT / "papers/no-free-parameters/lean.md"
BEGIN = "<!-- candidate-tests:start -->"
END = "<!-- candidate-tests:end -->"
RESULTS = {"acceptance", "exclusion", "uniqueness", "inheritance", "component", "open"}
APPLICATIONS = {"closed", "conditional", "supporting", "unassessed"}


def registered_checks():
    tree = ast.parse((ROOT / "scripts/check_lean_axioms.py").read_text())
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == "checks" for t in node.targets
        ):
            return dict(ast.literal_eval(node.value))
    raise ValueError("Lean check registry not found")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(data, *, require_lean_audit=False):
    require(data.get("schema_version") == 1, "Unknown candidate-test schema")
    tests = data["tests"]
    entries = data["candidates"]
    test_ids = {t["id"] for t in tests}
    require(len(test_ids) == len(tests), "Duplicate test id")
    require(len({c["id"] for c in entries}) == len(entries), "Duplicate candidate id")
    registered = registered_checks()
    check_paths = set()
    sources = set()
    for entry in entries:
        name = entry["id"]
        require(entry["result"] in RESULTS, f"{name}: unknown result")
        require(entry["application"] in APPLICATIONS, f"{name}: unknown application status")
        for key in ("label", "scope", "same_objects", "reason"):
            require(bool(entry.get(key)), f"{name}: missing {key}")
        require(set(entry["tests"]) <= test_ids, f"{name}: unknown test")
        conditions = entry["application_conditions"]
        if entry["application"] == "conditional":
            require(bool(conditions), f"{name}: conditional application needs explicit conditions")
        if entry["application"] == "closed":
            require(not conditions, f"{name}: unresolved conditions cannot be reported closed")
        if entry["result"] == "acceptance":
            require(entry["application"] == "closed", f"{name}: acceptance must have a closed witness")
            require(bool(entry.get("witness")), f"{name}: acceptance requires an actual witness")
        if entry["result"] in {"component", "inheritance"}:
            require(entry["application"] == "supporting", f"{name}: a supporting test is not a verdict")
        proofs = entry["proofs"]
        if entry["result"] not in {"open", "component"}:
            require(bool(proofs), f"{name}: mathematical result needs checked proof references")
        for proof in proofs:
            source, check = proof["source"], proof["check"]
            require(check in registered, f"{name}: unregistered check {check}")
            source_text = (ROOT / source).read_text()
            leaf = proof["declaration"].rsplit(".", 1)[-1]
            require(re.search(r"\btheorem\s+" + re.escape(leaf) + r"\b", source_text),
                    f"{name}: theorem missing: {proof['declaration']}")
            reports = re.findall(r"^#print\s+axioms\s+(\S+)", (ROOT / check).read_text(), re.M)
            require(any(r.rsplit(".", 1)[-1] == leaf for r in reports),
                    f"{name}: theorem has no registered axiom report: {leaf}")
            require(len(reports) == registered[check], f"{name}: check report count differs")
            sources.add(source)
            check_paths.add(check)
        for evidence in entry.get("diagnostics", []):
            require((ROOT / evidence).is_file(), f"{name}: missing diagnostic {evidence}")
    require(set(data["source_sha256"]) == sources, "Source hash coverage differs from proof references")
    for source in sources:
        actual = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
        require(actual == data["source_sha256"][source],
                f"Source changed; review its candidate entries before refreshing provenance: {source}")
    audit_status = "not_requested"
    if require_lean_audit:
        audit = json.loads((ROOT / ".lake/check-audit/last-run.json").read_text())
        require(audit["status"] == "passed", "Lean audit has not passed")
        checked = {r["path"] for r in audit["results"]}
        require(check_paths <= checked, "Current Lean audit does not cover every ledger proof")
        audit_status = "passed"
    return {"status": "passed", "kind": "candidate-ledger consistency and proof provenance",
            "candidates": len(entries), "test_groups": len(tests),
            "results": dict(sorted(Counter(c["result"] for c in entries).items())),
            "applications": dict(sorted(Counter(c["application"] for c in entries).items())),
            "referenced_sources": len(sources), "registered_check_files": len(check_paths),
            "lean_audit": audit_status,
            "scope": "Only the named constructors and stated application conditions; no exhaustive classification is inferred."}


def summary(data):
    lines = [BEGIN, "## Global acceptance and elimination tests", "",
        "The [candidate ledger](verification/candidate-tests.json) records the same kernel,",
        "action, state and response in every test. Acceptance requires an actual recursive",
        "analytic witness. One contradictory subset of necessary requirements eliminates",
        "a candidate in the stated scope; other successful component tests cannot undo it.",
        "Alternative exclusion routes are alternatives, not cumulative obligations.", "",
        "`Closed` means closed for the named constructor and parameter range. `Conditional`",
        "means the obstruction is proved but its listed application conditions must be supplied.",
        "`Supporting` entries are reusable lemmas or component checks, not candidate acceptance.",
        "The ledger is a catalogue of the current constructions, not a theorem that they exhaust",
        "all geometries. Full specifications and geometric families remain distinct scopes.", "",
        "| Candidate / route | Result | Application | Decisive test |",
        "| --- | --- | --- | --- |"]
    for c in data["candidates"]:
        label = c["label"]
        if c["proofs"]:
            label = f"[{label}](../../{c['proofs'][0]['source']})"
        lines.append(f"| {label} | {c['result'].capitalize()} | {c['application'].capitalize()} | {c['summary']} |")
    lines += ["", "Run `make candidate-tests` to recheck Lean evidence, axiom reports and ledger provenance.",
        "`make check` includes this target. `python3 scripts/check_candidate_tests.py --write-summary`",
        "refreshes this table from the reviewed ledger. Source changes require an explicit",
        "ledger review; successful arithmetic diagnostics alone cannot promote a candidate.", END]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-lean-audit", action="store_true")
    parser.add_argument("--write-summary", action="store_true")
    args = parser.parse_args()
    try:
        data = json.loads(REGISTRY.read_text())
        result = validate(data, require_lean_audit=args.require_lean_audit)
        block = summary(data)
        text = SUMMARY.read_text()
        if args.write_summary:
            if BEGIN in text and END in text:
                start, rest = text.split(BEGIN, 1)
                _, end = rest.split(END, 1)
                text = start + block + end
            else:
                title, body = text.split("\n", 1)
                text = title + "\n\n" + block + "\n" + body
            SUMMARY.write_text(text)
        else:
            require(BEGIN in text and END in text and
                    text.split(BEGIN, 1)[1].split(END, 1)[0] == block.split(BEGIN, 1)[1].split(END, 1)[0],
                    "Candidate summary is stale; review then run --write-summary")
        (ROOT / "checks/candidate-test-report.json").write_text(json.dumps(result, indent=2) + "\n")
        print(f"Candidate ledger passed: {result['candidates']} entries, {result['test_groups']} test groups, "
              f"{result['registered_check_files']} registered Lean check files.")
    except (ValueError, KeyError, OSError) as exc:
        raise SystemExit(f"Candidate ledger failed: {exc}") from exc


if __name__ == "__main__":
    main()
