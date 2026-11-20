#!/usr/bin/env python3
"""Export Drk/Papers recursively, including transitive project-local imports.

Run from any directory:
    python3 /path/to/v2/scripts/export_papers_lean.py
    python3 /path/to/v2/scripts/export_papers_lean.py --output /path/to/export.txt

External libraries (e.g. Mathlib and Init) are listed, not bundled. Original
source bytes are preserved between file markers; this is a text archive, not
a compilable Lean module. No Lean installation or Python packages are needed.
"""

import argparse
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "Drk" / "Papers"
TOKEN = re.compile(
    r"/-|-/|--|(?:«[^»]+»|[\w']+)(?:\.(?:«[^»]+»|[\w']+))*|[^\s]"
)


def imported_modules(source):
    """Read imports from the Lean header, ignoring nested and line comments."""
    depth = 0
    skip_until = 0
    expecting_module = False
    for match in TOKEN.finditer(source):
        if match.start() < skip_until:
            continue
        token = match.group()
        if token == "/-":
            depth += 1
        elif depth:
            if token == "-/":
                depth -= 1
        elif token == "--":
            newline = source.find("\n", match.end())
            skip_until = len(source) if newline == -1 else newline
        elif expecting_module:
            yield token
            expecting_module = False
        elif token == "import":
            expecting_module = True
        elif token not in {"module", "prelude", "public", "private", "meta"}:
            break


def collect_sources():
    pending = sorted(SOURCE.rglob("*.lean"))
    if not pending:
        raise ValueError(f"No Lean files found in {SOURCE}")
    sources = {}
    external = set()
    while pending:
        path = pending.pop()
        if path in sources:
            continue
        contents = path.read_bytes()
        sources[path] = contents
        for module in imported_modules(contents.decode("utf-8-sig")):
            parts = [part.strip("«»") for part in module.split(".")]
            dependency = ROOT.joinpath(*parts).with_suffix(".lean")
            if dependency.is_file():
                pending.append(dependency)
            elif parts[0] == "Drk":
                raise ValueError(
                    f"Missing local import {module} in {path.relative_to(ROOT)}"
                )
            else:
                external.add(module)
    return sources, external


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, default=ROOT / "output" / "papers_lean.txt",
        help="Destination text file (default: v2/output/papers_lean.txt)",
    )
    args = parser.parse_args()
    output = args.output.expanduser().resolve()
    if output.suffix.lower() != ".txt":
        parser.error("Output must have a .txt extension to protect source files.")

    try:
        sources, external = collect_sources()
        paths = sorted(sources, key=lambda path: path.relative_to(ROOT).as_posix())
        header = [
            "Lean source export", "Source: Drk/Papers (all subfolders)",
            "Includes transitive project-local imports, each file once.",
            f"Files: {len(paths)}", "", "File index:",
            *(path.relative_to(ROOT).as_posix() for path in paths),
            "", "External imports (source not bundled):", *sorted(external), "",
        ]
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("wb") as stream:
            stream.write(("\n".join(header) + "\n").encode("utf-8"))
            for path in paths:
                name = path.relative_to(ROOT).as_posix()
                stream.write(f"\n===== BEGIN FILE: {name} =====\n".encode("utf-8"))
                stream.write(sources[path])
                stream.write(f"\n===== END FILE: {name} =====\n".encode("utf-8"))
        print(f"Exported {len(paths)} Lean files to {output}")
        print(f"Size: {output.stat().st_size:,} bytes")
        print(f"External imports listed but not bundled: {len(external)}")
    except (OSError, UnicodeError, ValueError) as error:
        parser.exit(1, f"Export failed: {error}\n")


if __name__ == "__main__":
    main()
