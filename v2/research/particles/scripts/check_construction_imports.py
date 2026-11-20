#!/usr/bin/env python3
"""Read-only audit of the positive construction's local Lean import closure.

This checks dependency architecture, not semantic faithfulness, theorem content,
or physical interpretation.  Lean compilation and the declaration/axiom audit
remain separate checks.  External library imports are not traversed.
"""
from collections import deque
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ROOTS = (
    "Particles.ModePhaseMatter",
    "Particles.FullFrameColumns",
    "Particles.FullFrameBifundamental",
    "Particles.ModeFrameRight",
    "Particles.RectangularCoefficients",
    "Particles.BifundamentalCopies",
    "Particles.BifundamentalEnvelope",
    "Particles.RightTranslationAudit",
    "Particles.DRKConstructionBridge",
)
FORBIDDEN = frozenset("Particles." + name for name in (
    "PhaseMatterObstruction", "ReducedMatterPhaseObstruction", "ModeCycleParity",
    "MatterConstantQuotient", "ReducedCycleSectors", "GenerationAudit",
))
EXTERNAL_ROOTS = frozenset({"Mathlib", "Lean", "Init", "Std", "Lake"})
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def imports(source):
    """Parse the import header, including nested comments and Lean modifiers.

    Stops at the first body command, so strings and documentation examples in
    the body cannot introduce spurious dependencies.  Unsupported import names
    fail explicitly instead of being silently skipped.
    """
    position = 0

    def token():
        nonlocal position
        while position < len(source):
            if source[position].isspace():
                position += 1
            elif source.startswith("--", position):
                end = source.find("\n", position)
                position = len(source) if end < 0 else end + 1
            elif source.startswith("/-", position):
                depth = 1
                position += 2
                while depth and position < len(source):
                    if source.startswith("/-", position):
                        depth += 1
                        position += 2
                    elif source.startswith("-/", position):
                        depth -= 1
                        position += 2
                    else:
                        position += 1
                if depth:
                    raise ValueError("Unterminated block comment in import header")
            else:
                break
        match = MODULE_NAME.match(source, position)
        if match:
            position = match.end()
            return match.group()
        if position == len(source):
            return ""
        value = source[position]
        position += 1
        return value

    current = token()
    if current == "module":
        current = token()
    if current == "prelude":
        current = token()
    result = []
    while current:
        if current == "public":
            current = token()
        if current == "meta":
            current = token()
        if current != "import":
            break
        current = token()
        if current == "all":
            current = token()
        if not MODULE_NAME.fullmatch(current):
            raise ValueError(f"Missing or unsupported import name: {current!r}")
        result.append(current)
        current = token()
    return result


def audit(root=ROOT):
    """Return a JSON-serializable report without changing any source or artifact."""
    root = Path(root).resolve()
    queue = deque((module, [module]) for module in ROOTS)
    visited, edges, external = set(), set(), set()
    errors, forbidden_paths = [], {}
    while queue:
        module, chain = queue.popleft()
        if module in visited:
            continue
        visited.add(module)
        if module in FORBIDDEN:
            forbidden_paths[module] = chain
        path = root.joinpath(*module.split(".")).with_suffix(".lean")
        try:
            path.resolve().relative_to(root)
            if not path.is_file():
                raise ValueError(f"Missing local module: {module}")
            dependencies = imports(path.read_text(encoding="utf-8"))
            for dependency in dependencies:
                target = root.joinpath(*dependency.split(".")).with_suffix(".lean")
                if target.is_file():
                    edges.add((module, dependency))
                    queue.append((dependency, chain + [dependency]))
                elif dependency.split(".")[0] in EXTERNAL_ROOTS:
                    external.add(dependency)
                else:
                    raise ValueError(f"Missing local or disallowed external import: {dependency}")
        except (OSError, UnicodeError, ValueError) as exc:
            errors.append({"module": module, "error": str(exc), "path": chain})
    report = {
        "success": not errors and not forbidden_paths,
        "scope": "local import architecture only; not semantic faithfulness",
        "roots": list(ROOTS),
        "root_modules": len(ROOTS),
        "local_modules": len(visited),
        "local_import_edges": len(edges),
        "external_library_imports": len(external),
        "external_library_roots": sorted({name.split(".")[0] for name in external}),
        "forbidden": sorted(forbidden_paths),
        "errors": errors,
    }
    if forbidden_paths:
        report["forbidden_paths"] = forbidden_paths
    return report


def verify(root=ROOT):
    """Integration API: return a passing report, otherwise fail the caller's check."""
    report = audit(root)
    if not report["success"]:
        raise RuntimeError("Construction import audit failed: " + json.dumps(report))
    return report


if __name__ == "__main__":
    result = audit()
    print(json.dumps(result, indent=2))
    sys.exit(0 if result["success"] else 1)
