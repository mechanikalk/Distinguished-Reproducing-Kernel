#!/usr/bin/env python3
"""Build the paper's sole check module and audit every requested axiom report."""
from pathlib import Path
import re
import sys

from lean_check_runner import main


def main_paper():
    root = Path(__file__).resolve().parents[1]
    check_path = "checks/PaperChecks.lean"
    try:
        source = (root / check_path).read_text()
    except OSError as exc:
        print(f"Cannot read paper checks: {exc}", file=sys.stderr)
        return 1

    # PaperChecks uses one complete, uncommented command per line. Register the
    # exact count requested by that checked-in source, then require the compiler
    # log to contain exactly that many axiom reports. The runner also rejects
    # warnings, sorryAx, missing reports, and unapproved axiom dependencies.
    requests = re.findall(r"(?m)^#print axioms ([A-Za-z_][A-Za-z_0-9'.]*)$", source)
    commands = re.findall(r"(?m)^\s*#print\s+axioms\b.*$", source)
    if not requests or len(requests) != len(commands):
        print("PaperChecks must contain one valid #print axioms NAME per line.",
              file=sys.stderr)
        return 1
    if len(requests) != len(set(requests)):
        print("Duplicate paper axiom-report declarations are not permitted.",
              file=sys.stderr)
        return 1

    return main(root, [(check_path, len(requests))],
                {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    raise SystemExit(main_paper())
