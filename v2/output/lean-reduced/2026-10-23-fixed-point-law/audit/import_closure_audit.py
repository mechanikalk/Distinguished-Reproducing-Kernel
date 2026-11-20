#!/usr/bin/env python3
"""Compare archived and current Lean import closures without compiling or editing.

Defaults are relative to this script's package directory. The baseline is read
inside the pass-2 tar archive without extraction. Only source/Drk/**/*.lean is
considered a project proof module; the umbrella, check harness, and Lake file
are deliberately excluded. External Mathlib dependencies are read on demand
from the current pinned checkout. No recursive traversal of .lake occurs.

This is a static import audit, not a proof-compilation or axiom audit. Both
snapshots are resolved against the same Mathlib sources. Output is JSON on
stdout; the script writes no files.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import tarfile
from functools import cache
from pathlib import Path

IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", re.M)
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def strip_comments_and_strings(source: str) -> str:
    """Strip nested Lean /- -/ comments, -- comments, and quoted strings."""
    result: list[str] = []
    index = 0
    depth = 0
    quoted = False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair == "/-":
                depth += 1
                index += 2
            elif pair == "-/":
                depth -= 1
                index += 2
            else:
                if char == "\n":
                    result.append("\n")
                index += 1
        elif quoted:
            if char == "\\":
                index += 2
            elif char == '"':
                quoted = False
                result.append(" ")
                index += 1
            else:
                if char == "\n":
                    result.append("\n")
                index += 1
        elif pair == "/-":
            depth = 1
            result.append(" ")
            index += 2
        elif pair == "--":
            end = source.find("\n", index)
            index = len(source) if end == -1 else end
        elif char == '"':
            quoted = True
            result.append(" ")
            index += 1
        else:
            result.append(char)
            index += 1
    return "".join(result)


def imports(source: str) -> list[str]:
    return [name for match in IMPORT.finditer(strip_comments_and_strings(source))
            for name in MODULE_NAME.findall(match.group(1))]


def module_name(relative_path: Path) -> str:
    return ".".join(relative_path.with_suffix("").parts)


def archive_modules(archive: Path) -> dict[str, str]:
    modules = {}
    with tarfile.open(archive, "r:gz") as package:
        for member in package.getmembers():
            if not member.isfile() or not member.name.endswith(".lean"):
                continue
            marker = "/source/Drk/"
            if marker not in member.name:
                continue
            relative = Path("Drk") / member.name.split(marker, 1)[1]
            handle = package.extractfile(member)
            assert handle is not None
            modules[module_name(relative)] = handle.read().decode("utf-8")
    if not modules:
        raise ValueError(f"No source/Drk/*.lean modules in {archive}")
    return modules


def main() -> None:
    package = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=package / "pass-2/fixed-point-law-lean-reduced.tar.gz")
    parser.add_argument("--source", type=Path, default=package / "source")
    parser.add_argument("--mathlib", type=Path)
    args = parser.parse_args()
    source = args.source.resolve()
    mathlib = (args.mathlib or source / ".lake/packages/mathlib").resolve()
    before_sources = archive_modules(args.baseline)
    after_sources = {module_name(path.relative_to(source)): path.read_text()
                     for path in sorted((source / "Drk").rglob("*.lean"))}
    before = {name: imports(text) for name, text in before_sources.items()}
    after = {name: imports(text) for name, text in after_sources.items()}
    missing_mathlib: set[str] = set()

    @cache
    def external_imports(name: str) -> tuple[str, ...]:
        path = mathlib.joinpath(*name.split(".")).with_suffix(".lean")
        if not path.is_file():
            missing_mathlib.add(name)
            return ()
        return tuple(imports(path.read_text()))

    def summarize(project: dict[str, list[str]]) -> tuple[dict, set[str]]:
        seen: set[str] = set()
        pending = [item for values in project.values() for item in values]
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name.startswith("Drk."):
                if name not in project:
                    raise ValueError(f"Missing project module: {name}")
                pending.extend(project[name])
            elif name.startswith("Mathlib."):
                pending.extend(external_imports(name))
            # Lean, Init, Batteries, Aesop, Qq, etc. are terminal references.
            # Their own dependency closures are outside the reported metric.
        direct = [item for values in project.values() for item in values]
        closure = {name for name in seen if name.startswith("Mathlib.")}
        summary = {
            "project_module_count": len(project),
            "direct_import_count": len(direct),
            "unique_direct_import_count": len(set(direct)),
            "direct_project_import_count": sum(name.startswith("Drk.") for name in direct),
            "direct_mathlib_import_count": sum(name.startswith("Mathlib.") for name in direct),
            "external_mathlib_closure_count": len(closure),
            "direct_imports_by_project_module": dict(sorted(project.items())),
        }
        return summary, closure

    before_summary, before_closure = summarize(before)
    after_summary, after_closure = summarize(after)
    if missing_mathlib:
        raise ValueError(f"Missing Mathlib sources: {sorted(missing_mathlib)}")
    manifest = json.loads((source / "lake-manifest.json").read_text())
    mathlib_pin = next((item for item in manifest.get("packages", []) if item.get("name") == "mathlib"), {})
    changed = {}
    for name in sorted(before.keys() | after.keys()):
        old, new = before.get(name, []), after.get(name, [])
        if old != new:
            changed[name] = {"removed": [x for x in old if x not in new],
                             "added": [x for x in new if x not in old]}
    result = {
        "audit_kind": "static_import_closure; not compilation",
        "baseline_archive": str(args.baseline.resolve()),
        "baseline_archive_sha256": hashlib.sha256(args.baseline.read_bytes()).hexdigest(),
        "current_source": str(source),
        "mathlib_source": str(mathlib),
        "mathlib_revision": mathlib_pin.get("rev"),
        "scope": "All source/Drk/**/*.lean proof modules; excludes Drk.lean, checks, and lakefile. External closure follows Mathlib.* only.",
        "comments": "Nested block comments, line comments, and quoted strings are stripped before recognizing imports. No files are extracted, compiled, or modified.",
        "before": before_summary,
        "after": after_summary,
        "changed_imports": changed,
        "removed_external_mathlib_modules": sorted(before_closure - after_closure),
        "added_external_mathlib_modules": sorted(after_closure - before_closure),
        "external_mathlib_closure_reduction": len(before_closure) - len(after_closure),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
