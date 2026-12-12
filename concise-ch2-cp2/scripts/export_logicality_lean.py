#!/usr/bin/env python3
"""Export Logicality sources, check modules, and recursive local dependencies.

Run from any directory:
    python3 /path/to/v2/scripts/export_logicality_lean.py

Output: v2/output/logicality_lean.txt, including pinned build configuration,
dependency ordering, an import graph, and SHA-256 hashes. Missing local imports
fail by default. --allow-missing-imports creates an explicitly incomplete
working-tree snapshot when a referenced source file is currently unavailable.
External library source is listed but not bundled. Source files are never edited.
"""

import argparse
from pathlib import Path
import subprocess
import tempfile

from export_hilbert_polya_lean import build_export


ROOT = Path(__file__).resolve().parents[1]
ENTRY = "Drk/Papers/Logicality.lean"


def logicality_sources(root):
    yield root / ENTRY
    yield from sorted((root / "Drk/Papers/Logicality").rglob("*.lean"))
    yield from sorted((root / "checks").glob("Logicality*.lean"))
    yield root / "lakefile.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output/logicality_lean.txt")
    parser.add_argument("--allow-missing-imports", action="store_true",
                        help="Export available sources and flag missing local imports")
    args = parser.parse_args()
    output = args.output.expanduser().resolve()
    if output.suffix.lower() != ".txt":
        parser.error("Output must have a .txt extension.")
    try:
        data, count, external_count = build_export(
            ROOT, entry=ENTRY, title="Logicality", select_sources=logicality_sources,
            allow_missing_imports=args.allow_missing_imports,
        )
        output.parent.mkdir(parents=True, exist_ok=True)
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as stream:
                temporary = Path(stream.name)
                stream.write(data)
            temporary.replace(output)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
        print(f"Exported {count} Lean files plus 2 dependency configuration files to {output}")
        print(f"Size: {len(data):,} bytes; external imports recorded: {external_count}")
        for line in data.decode("utf-8").split("\n===== BEGIN FILE:", 1)[0].splitlines():
            if line.startswith("Dependency status:") or " (expected " in line:
                print(line)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Export failed: {error}\n")


if __name__ == "__main__":
    main()
