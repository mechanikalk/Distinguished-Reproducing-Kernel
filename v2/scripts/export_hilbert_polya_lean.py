#!/usr/bin/env python3
"""Export the isolated Hilbert-Polya checkout and all local Lean dependencies.

Run from any directory:
    python3 /path/to/v2/scripts/export_hilbert_polya_lean.py

The default output is v2/output/hilbert_polya_lean.txt. Includes working-tree
sources, check modules, build configuration, pinned package revisions, a local
import graph, and SHA-256 hashes. Third-party source and build caches are not
bundled. The output is a text archive, not a single compilable Lean module.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from export_papers_lean import imported_modules


WORKSPACE = Path(__file__).resolve().parents[1]
DEFAULT_SOURCE = WORKSPACE / "research" / "hilbert-polya"
SKIP_DIRS = {"output", "build", "__pycache__"}
EXTERNAL_NAMESPACES = {"Init", "Lean", "Std", "Lake", "Mathlib"}


def lean_files(root):
    """Find project sources without walking package caches or generated exports."""
    for directory, subdirs, filenames in os.walk(root):
        subdirs[:] = sorted(name for name in subdirs
                           if not name.startswith(".") and name not in SKIP_DIRS)
        for name in sorted(filenames):
            if name.endswith(".lean"):
                yield Path(directory) / name


def git_value(root, *args):
    return subprocess.check_output(
        ["git", "-C", str(root), *args], text=True, encoding="utf-8"
    ).strip()


def build_export(root, *, entry="HilbertPolya.lean", title="Hilbert-Polya",
                 select_sources=lean_files, allow_missing_imports=False):
    if not (root / entry).is_file():
        raise ValueError(f"{entry} not found in {root}")
    pending = sorted(select_sources(root))
    initial_sources = set(pending)
    sources, graph, external = {}, {}, set()
    missing = set()
    while pending:
        path = pending.pop()
        name = path.relative_to(root).as_posix()
        if name in sources:
            continue
        if not path.resolve().is_relative_to(root):
            raise ValueError(f"Source points outside this checkout: {name}")
        sources[name] = path.read_bytes()
        graph[name] = []
        for module in imported_modules(sources[name].decode("utf-8-sig")):
            dependency = root / (module.replace(".", "/") + ".lean")
            if dependency.is_file():
                graph[name].append(dependency.relative_to(root).as_posix())
                pending.append(dependency)
            elif module.split(".")[0] in EXTERNAL_NAMESPACES:
                external.add(module)
            elif allow_missing_imports:
                missing.add((name, module))
            else:
                raise ValueError(f"Unresolved import {module} in {name}")

    # Dependency-first order makes the archive easier to read and detects cycles.
    ordered, visiting, visited = [], set(), set()

    def visit(name):
        if name in visiting:
            raise ValueError(f"Local import cycle at {name}")
        if name in visited:
            return
        visiting.add(name)
        for dependency in sorted(set(graph[name])):
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)

    for name in sorted(sources):
        visit(name)
    lean_count = len(sources)
    for name in ("lean-toolchain", "lake-manifest.json"):
        sources[name] = (root / name).read_bytes()
    manifest = json.loads(sources["lake-manifest.json"])
    branch = git_value(root, "branch", "--show-current") or "(detached HEAD)"
    commit = git_value(root, "rev-parse", "HEAD")
    dirty = bool(git_value(root, "status", "--porcelain", "--untracked-files=normal"))
    file_order = ["lean-toolchain", "lake-manifest.json", *ordered]
    lines = [
        f"{title} Lean source export",
        f"Source repository: {root}", f"Branch: {branch}", f"HEAD: {commit}",
        f"Exported at (UTC): {datetime.now(timezone.utc).isoformat()}",
        f"Uncommitted/untracked work present: {'yes' if dirty else 'no'}",
        "Content is the current working tree, including untracked Lean files.",
        f"Lean files: {lean_count} (including lakefile.lean)",
        ("Includes all local Lean sources and check modules, with recursive imports."
         if select_sources is lean_files else
         "Includes selected Lean sources and checks, plus recursive local imports."),
        "Local imports resolve exclusively within this repository.",
        "Sources are ordered with local dependencies before their importers.",
        "Third-party sources and caches are not bundled; pinned revisions follow.",
        "This is a text archive, not a single compilable Lean module.",
        "", "Pinned environment:", sources["lean-toolchain"].decode().strip(),
    ]
    status = (f"INCOMPLETE: {len(missing)} unresolved local import(s)"
              if missing else "Complete local import closure")
    lines.insert(7, f"Dependency status: {status}")
    for package in manifest["packages"]:
        lines.append(f"{package['name']}: {package['rev']} ({package['url']})")
    lines.extend(["", "File index (SHA-256 | bytes | repository-relative path):"])
    for name in file_order:
        data = sources[name]
        lines.append(f"{hashlib.sha256(data).hexdigest()} | {len(data)} | {name}")
    lines.extend(["", "Local import graph (importer -> dependencies):"])
    for name in ordered:
        lines.append(f"{name} -> {', '.join(sorted(set(graph[name]))) or '(none)'}")
    if missing:
        lines.extend(["", "UNRESOLVED LOCAL IMPORTS — source files unavailable:"])
        for name, module in sorted(missing):
            lines.append(f"{name} -> {module} (expected {module.replace('.', '/')}.lean)")
        lines.append("This snapshot does not contain a complete buildable local dependency set.")
    lines.extend(["", "External imports (source not bundled):", *sorted(external), ""])
    chunks = [("\n".join(lines) + "\n").encode("utf-8")]
    for name in file_order:
        chunks.extend([
            f"\n===== BEGIN FILE: {name} =====\n".encode("utf-8"), sources[name],
            f"\n===== END FILE: {name} =====\n".encode("utf-8"),
        ])
    # Avoid replacing a good export with a snapshot taken across active edits.
    if set(select_sources(root)) != initial_sources:
        raise ValueError("Lean files were added/removed during export; rerun.")
    for name, data in sources.items():
        if (root / name).read_bytes() != data:
            raise ValueError(f"Source changed during export: {name}; rerun.")
    return b"".join(chunks), lean_count, len(external)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--output", type=Path,
                        default=WORKSPACE / "output" / "hilbert_polya_lean.txt")
    args = parser.parse_args()
    root = args.source.expanduser().resolve()
    output = args.output.expanduser().resolve()
    if output.suffix.lower() != ".txt":
        parser.error("Output must have a .txt extension.")
    if output.is_relative_to(root):
        parser.error("Save the export outside the research checkout.")
    try:
        data, lean_count, external_count = build_export(root)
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
        print(f"Exported {lean_count} Lean files plus 2 dependency configuration files to {output}")
        print(f"Size: {len(data):,} bytes; external imports recorded: {external_count}")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Export failed: {error}\n")


if __name__ == "__main__":
    main()
