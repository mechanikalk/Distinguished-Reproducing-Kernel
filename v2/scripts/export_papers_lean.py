#!/usr/bin/env python3
"""Export Lean sources recursively, including transitive project-local imports.

Run from any directory:
    python3 /path/to/v2/scripts/export_papers_lean.py
    python3 /path/to/v2/scripts/export_papers_lean.py --output /path/to/export.txt

For another source directory, pass --source and --project-root. Use repeated
--import-root options for additional local module directories. Drk/Papers
remains the default source, with output at v2/output/papers_lean.txt.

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


def collect_sources(source=SOURCE, project_root=ROOT, import_roots=()):
    roots = list(dict.fromkeys([source, *import_roots, project_root]))
    pending = sorted(source.rglob("*.lean"))
    if not pending:
        raise ValueError(f"No Lean files found in {source}")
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
            candidates = [root.joinpath(*parts).with_suffix(".lean") for root in roots]
            dependency = next((path for path in candidates if path.is_file()), None)
            if dependency is not None:
                pending.append(dependency)
            elif parts[0] == "Drk":
                raise ValueError(
                    f"Missing local import {module} in {path.relative_to(project_root)}"
                )
            else:
                external.add(module)
    return sources, external


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE,
                        help="Source directory to export recursively")
    parser.add_argument("--project-root", type=Path, default=ROOT,
                        help="Project directory used for module paths and file labels")
    parser.add_argument("--import-root", type=Path, action="append", default=[],
                        help="Additional local module directory (repeatable)")
    parser.add_argument(
        "--output", type=Path,
        help="Destination text file (default: v2/output/<source name>_lean.txt)",
    )
    args = parser.parse_args()
    source = args.source.expanduser().resolve()
    project_root = args.project_root.expanduser().resolve()
    import_roots = [path.expanduser().resolve() for path in args.import_root]
    output_name = "papers" if source == SOURCE else source.name.replace("-", "_")
    output = (args.output or ROOT / "output" / f"{output_name}_lean.txt").expanduser().resolve()
    if output.suffix.lower() != ".txt":
        parser.error("Output must have a .txt extension to protect source files.")

    try:
        for directory in [source, project_root, *import_roots]:
            if not directory.is_dir():
                raise ValueError(f"Directory not found: {directory}")
            directory.relative_to(project_root)
        sources, external = collect_sources(source, project_root, import_roots)
        paths = sorted(sources, key=lambda path: path.relative_to(project_root).as_posix())
        header = [
            "Lean source export",
            f"Source: {source.relative_to(project_root).as_posix()} (all subfolders)",
            "Includes transitive project-local imports, each file once.",
            f"Files: {len(paths)}", "", "File index:",
            *(path.relative_to(project_root).as_posix() for path in paths),
            "", "External imports (source not bundled):", *sorted(external), "",
        ]
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("wb") as stream:
            stream.write(("\n".join(header) + "\n").encode("utf-8"))
            for path in paths:
                name = path.relative_to(project_root).as_posix()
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
