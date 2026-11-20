#!/usr/bin/env python3
"""Export the Particles Lean package with its complete local import closure.

Run from any directory:
    python3 /path/to/v2/scripts/export_particles_lean.py

Writes v2/output/particles_lean.txt with particle modules, bundled Drk and
HilbertPolya sources, Lean checks, pinned build configuration, dependency
ordering, an import graph, and SHA-256 hashes. Untracked working-tree sources
are included. External library source and build caches are not bundled.
Missing local imports fail without replacing the previous export.
"""

import argparse
from pathlib import Path
import subprocess
import tempfile

from export_hilbert_polya_lean import build_export


WORKSPACE = Path(__file__).resolve().parents[1]
SOURCE = WORKSPACE / "research" / "particles"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=WORKSPACE / "output" / "particles_lean.txt")
    args = parser.parse_args()
    output = args.output.expanduser().resolve()
    if output.suffix.lower() != ".txt":
        parser.error("Output must have a .txt extension.")
    if output.is_relative_to(SOURCE):
        parser.error("Save the export outside the source package.")
    try:
        data, count, external_count = build_export(
            SOURCE, entry="Particles.lean", title="Particles",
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
        print("Dependency status: Complete local import closure")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Export failed: {error}\n")


if __name__ == "__main__":
    main()
