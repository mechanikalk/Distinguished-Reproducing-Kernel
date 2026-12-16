#!/usr/bin/env python3
"""Check exact source spans and the evidence attached to proved mappings.

This validates recorded correspondence evidence, not mathematical equivalence
of a TeX statement and a Lean type. That review remains explicit in the ledger.
No statuses or source mappings are changed by this command.
"""

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def locations(value):
    if isinstance(value, dict):
        if "declaration" in value and "path" in value:
            yield value
        for child in value.values():
            yield from locations(child)
    elif isinstance(value, list):
        for child in value:
            yield from locations(child)


def check_compiled_location(loc, compiled):
    path, name = loc["path"], loc["declaration"]
    require(name in compiled, f"Missing compiled declaration: {name}")
    require(compiled[name]["module"].replace(".", "/") + ".lean" == path,
            f"Wrong owning module: {name}")
    source_lines = (ROOT / path).read_text().splitlines()
    require(1 <= loc["line"] <= len(source_lines), f"Invalid line: {name}")
    pattern = r"\b(?:theorem|def|abbrev|structure|inductive)\s+" + re.escape(name.rsplit(".", 1)[-1]) + r"(?:\s|[:({]|$)"
    require(re.search(pattern, source_lines[loc["line"] - 1]), f"Stale locator: {name}")


def check_cdi_display_coverage(ledger):
    scope = ledger["unnumbered_inventory_scope"]["CDI"]
    source = (ROOT / scope["source_path"]).read_text()
    require(not re.search(r"(?<!\\)%", source), "CDI parser requires comment-free source")
    require("$$" not in source, "Uninventoried double-dollar display syntax")
    alternate = r"\\begin\{(?:equation|align|alignat|flalign|gather|multline|eqnarray|displaymath|math)\*?\}"
    require(not re.search(alternate, source), "Uninventoried alternate display syntax")
    excluded_names = {"definition", "theorem", "proposition", "corollary", "lemma", "proof"}
    token = re.compile(r"\\(begin|end)\{([^}]+)\}|\\([\[\]])")
    stack, start, total, eligible = [], None, 0, []
    for match in token.finditer(source):
        action, environment, bracket = match.groups()
        line = source.count("\n", 0, match.start()) + 1
        if action == "begin":
            stack.append(environment)
        elif action == "end":
            require(stack and stack[-1] == environment, "Unbalanced CDI environment")
            stack.pop()
        elif bracket == "[":
            require(start is None, "Nested CDI display")
            start = (line, bool(excluded_names.intersection(stack)))
        else:
            require(start is not None, "Unmatched CDI display end")
            total += 1
            if not start[1]:
                eligible.append((start[0], line))
            start = None
    require(start is None and not stack, "Unclosed CDI source construct")
    recorded = [(item["line_start"], item["line_end"])
                for item in ledger["unnumbered_assertions"]
                if item["source"] == "CDI" and item.get("inventory_form") == "display"]
    require(sorted(recorded) == sorted(eligible), "Incomplete or duplicate CDI display coverage")
    stated = scope["display_coverage"]
    require(total == stated["total_displays"], "Wrong CDI total display count")
    require(len(eligible) == stated["eligible_displays"], "Wrong CDI eligible display count")
    require(total - len(eligible) == stated["excluded_displays"], "Wrong CDI excluded display count")


def main():
    ledger_path = ROOT / "provenance/compact-dual-source-ledger.json"
    report_path = ROOT / "verification/concise-audit.json"
    ledger = json.loads(ledger_path.read_text())
    report = json.loads(report_path.read_text())
    require(report["status"] == "passed", "Concise audit did not pass")
    require(sha(ROOT / "scripts/check_concise.py") == report["audit_script_sha256"],
            "Concise audit script changed since the recorded run")
    for path, digest in report["audit_helpers_sha256"].items():
        require(sha(ROOT / path) == digest, f"Stale axiom audit helper: {path}")
    for path, digest in report["source_sha256"].items():
        require(sha(ROOT / path) == digest, f"Stale Concise source: {path}")
    dependencies = json.loads((ROOT / report["dependency_report"]).read_text())
    compiled = {row["name"]: row for row in dependencies["declarations"]}

    for source in ledger["sources"]:
        path = ROOT / source["path"]
        require(sha(path) == source["sha256"], f"Changed manuscript: {path}")
        require(len(path.read_text().splitlines()) == source["line_count"],
                f"Changed manuscript line count: {path}")

    records = ledger["environments"] + ledger["unnumbered_assertions"]
    require(len({item["id"] for item in records}) == len(records), "Duplicate source ID")
    for item in records:
        lines = (ROOT / item["path"]).read_text().splitlines()
        require(1 <= item["line_start"] <= item["line_end"] <= len(lines),
                f"Invalid source span: {item['id']}")
        exact = "\n".join(lines[item["line_start"] - 1:item["line_end"]])
        key = "statement_tex" if "statement_tex" in item else "source_tex"
        hash_key = "statement_sha256" if key == "statement_tex" else "source_sha256"
        require(exact == item[key], f"Source text mismatch: {item['id']}")
        require(hashlib.sha256(exact.encode()).hexdigest() == item[hash_key],
                f"Source span hash mismatch: {item['id']}")

    check_cdi_display_coverage(ledger)

    proved = [item for item in ledger["environments"]
              if item["concise_status"] == "proved-in-concise"]
    for item in proved:
        cor = item["correspondence"]
        require(cor["coverage"] == "full-named-assertion", f"Partial mapping: {item['id']}")
        require(cor["unmatched_source_clauses"] == [], f"Unmatched clause: {item['id']}")
        require(cor["verification_report_sha256"] == sha(report_path),
                f"Stale proof report: {item['id']}")
        require(cor["verification_audit_started_utc"] == report["time_utc"],
                f"Stale audit time: {item['id']}")
        require(cor["verification_status"] == "full-build-and-axiom-audit-passed",
                f"Incomplete audit: {item['id']}")
        require(cor["declarations"], f"No mapped theorem: {item['id']}")
        for declaration in cor["declarations"]:
            name = declaration["declaration"]
            require(name in report["axiom_reports"], f"Missing theorem audit: {name}")
            require(compiled[name]["kind"] == "theorem", f"Not a theorem: {name}")
            require(set(cor["axiom_dependencies"][name]) == set(report["axiom_reports"][name]),
                    f"Mismatched theorem axioms: {name}")
        for loc in locations(item):
            path, name = loc["path"], loc["declaration"]
            if not path.startswith("Concise/"):
                continue
            require(path in cor["verification_source_sha256"], f"Unrecorded source: {path}")
            require(sha(ROOT / path) == cor["verification_source_sha256"][path],
                    f"Stale mapped source: {path}")
            check_compiled_location(loc, compiled)

    checked_components = 0
    for item in ledger["environments"]:
        for component in item["covered_components"]:
            if component.get("status") != "proved-in-concise":
                continue
            name = component["declaration"]
            require(name in report["axiom_reports"], f"Missing component theorem audit: {name}")
            require(component["verification_report_sha256"] == sha(report_path),
                    f"Stale component report: {name}")
            require(component["verification_source_sha256"] == sha(ROOT / component["path"]),
                    f"Stale component source: {name}")
            require(set(component["axioms"]) == set(report["axiom_reports"][name]),
                    f"Mismatched component axioms: {name}")
            for location in locations(component):
                check_compiled_location(location, compiled)
            checked_components += 1

    corrected_count = 0
    for issue in ledger["unnumbered_inventory_scope"]["CDI"]["source_issues"]:
        evidence = issue.get("corrected_source_evidence")
        if not evidence or evidence.get("verification_status") != "full-build-and-axiom-audit-passed":
            continue
        require(evidence["source_status_transfer"] is False,
                "A corrected formula must not transfer proof status to the printed original")
        require(evidence["verification_report_sha256"] == sha(report_path), "Stale correction report")
        for declaration in evidence["declarations"]:
            name, path = declaration["declaration"], declaration["path"]
            check_compiled_location(declaration, compiled)
            require(evidence["verification_source_sha256"][path] == sha(ROOT / path),
                    f"Stale correction source: {path}")
            require(set(evidence["axiom_dependencies"][name]) == set(report["axiom_reports"][name]),
                    f"Mismatched correction axioms: {name}")
        corrected_count += 1

    result = {
        "status": "passed",
        "time_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Exact recorded source spans, current compiled theorem evidence and locators; semantic correspondence is separately reviewed, and exhaustive prose coverage is not asserted.",
        "ledger_sha256": sha(ledger_path),
        "audit_script_sha256": sha(Path(__file__)),
        "concise_audit_sha256": sha(report_path),
        "named_environment_count": len(ledger["environments"]),
        "unnumbered_item_count": len(ledger["unnumbered_assertions"]),
        "whole_assertions_proved": len(proved),
        "whole_assertions_proved_by_source": dict(Counter(item["source"] for item in proved)),
        "checked_component_records": checked_components,
        "checked_correction_records": corrected_count,
        "unnumbered_inventory_scope": ledger["unnumbered_inventory_scope"],
    }
    output = ROOT / "verification/source-ledger-audit.json"
    output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(f"PASS: {len(records)} exact source records; {len(proved)} full named mappings with current proof evidence")


if __name__ == "__main__":
    main()
