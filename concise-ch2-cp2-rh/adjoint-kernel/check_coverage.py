"""Cross-check named Lean source declarations against an empty-kernel ledger.

This checks names, declaration kinds, record coverage and the modular rows.
Use the replay driver separately to check proof bodies and source hashes.
"""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "verification/adjoint-kernel/kernel.json.gz"
MODULAR = ROOT.parent / "concise-ch2-cp2-modular"
SKIP = {".build", "dist", "verification"}
JOINT = ("Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar."
         "Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.")
RH = JOINT + "RH."
KINDS = {"theorem": "theorem", "lemma": "theorem", "def": "definition",
         "abbrev": "definition", "inductive": "inductive", "structure": "inductive"}
NAME = r"[\w']+(?:\.[\w']+)*"
DECL = re.compile(r"(?:noncomputable\s+)?(" + "|".join(KINDS) + r")\s+(" + NAME + r")(?=\s|:|\(|\{|$)")
SCOPE = re.compile(r"(?:noncomputable\s+)?(namespace|section|end)(?:\s+(" + NAME + r"))?")
MARK = re.compile(r'/-|-/|--|"')
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def require(test, message):
    if not test:
        raise ValueError(message)


def code_lines(path):
    """Skip nested comments, line comments and single-line string contents."""
    depth = 0
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        pieces, pos = [], 0
        while match := MARK.search(line, pos):
            tok = match.group()
            if not depth:
                pieces.append(line[pos:match.start()])
                if tok == "--":
                    pos = len(line)
                    break
                if tok == '"':
                    string = STRING.match(line, match.start())
                    require(string, f"{path}:{number} unsupported multiline string")
                    pieces.append('""')
                    pos = string.end()
                    continue
                pieces.append(" ")
            depth += int(tok == "/-") - int(tok == "-/")
            require(depth >= 0, f"{path}:{number} unmatched comment end")
            pos = match.end()
        if not depth:
            pieces.append(line[pos:])
        yield number, "".join(pieces).rstrip()
    require(not depth, f"{path} unterminated comment")


def inventory():
    """Read the project's line-oriented command style. Reject unknown commands."""
    def unreadable(exc):
        raise exc

    entries, loaders = {}, []
    files = 0
    for folder, dirs, names in os.walk(ROOT, onerror=unreadable):
        dirs[:] = sorted(set(dirs) - SKIP)
        for filename in sorted(names):
            if not filename.endswith(".lean"):
                continue
            files += 1
            path = Path(folder) / filename
            scopes = []
            for number, line in code_lines(path):
                loc = f"{path.relative_to(ROOT)}:{number}"
                command = line.lstrip()
                if not command:
                    continue
                if match := SCOPE.fullmatch(command):
                    keyword, name = match.groups()
                    if keyword == "end":
                        require(scopes and scopes[-1][1] == name, f"{loc} unmatched end")
                        scopes.pop()
                    else:
                        require(keyword != "namespace" or name, f"{loc} missing namespace")
                        scopes.append((keyword, name))
                elif match := DECL.match(command):
                    keyword, name = match.groups()
                    prefix = [n for k, n in scopes if k == "namespace"]
                    full = ".".join([*prefix, name])
                    require(full not in entries, f"{loc} duplicate {full}")
                    entries[full] = (KINDS[keyword], loc)
                elif command.startswith("run_cmd "):
                    loaders.append(loc)
                elif command == line:
                    require(re.match(r"(?:import|open|variable|include|omit|set_option|"
                                     r"deriving|#print|local (?:infixl?|notation))\b", line),
                            f"{loc} unsupported command {line[:64]}")
            # Lean permits an anonymous section to extend to the end of a file.
            require(all(scope == ("section", None) for scope in scopes),
                    f"{path} unclosed named scope")
    require(files and entries, "No Lean source declarations found")
    print(f"RH sources: {files} Lean files, {len(entries)} named declarations")
    print("Excluded directories:", ", ".join(sorted(SKIP)))
    print("Source scan omits .lean.inc drivers, generated auxiliaries and run_cmd bodies.")
    print("run_cmd locations:", ", ".join(loaders) or "none")
    return entries


def ledger(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        rows, statements, _, _, count = json.load(f)
    declarations = {r[0]: r for r in rows}
    records = {r[0]: r for r in statements}
    require(len(declarations) == len(rows), f"{path} duplicate declaration")
    require(len(records) == len(statements) == count, f"{path} invalid statement count")
    require({r[0] for r in rows if r[1] == "theorem"} == records.keys(),
            f"{path} theorem names differ from recorded statement names")
    for name, kind, typ, deps, type_deps in rows:
        require(kind in {"theorem", "definition", "constructor", "inductive", "recursor"}
                and typ and set(type_deps) <= set(deps) <= declarations.keys(),
                f"{path} invalid declaration or missing dependency of {name}")
    print(f"{path}: {len(rows)} declarations, {count} recorded theorem statements")
    return declarations, records


def check(path):
    entries = inventory()
    rows, records = ledger(path)
    failures = []
    missing = Counter()
    for name, (kind, location) in entries.items():
        actual = rows[name][1] if name in rows else "missing"
        if actual != kind:
            missing[kind] += 1
            failures.append(f"{location} expected {kind}, got {actual} for {name}")
    for kind, total in sorted(Counter(k for k, _ in entries.values()).items()):
        print(f"  {kind}: {total - missing[kind]}/{total}")
    print(f"Unmatched source declarations: {sum(missing.values())}")
    if MODULAR.exists():
        prior, binders = ledger(MODULAR / "verification/kernel.json.gz")
        for label, old, current in (("declaration", prior, rows), ("theorem record", binders, records)):
            diff = [name for name in old if old[name] != current.get(name)]
            print(f"  Exact modular {label} matches: {len(old) - len(diff)}/{len(old)}")
            failures.extend(f"Changed or missing modular {label} {n}" for n in diff)
    else:
        print(f"Modular ledger comparison skipped. Sibling directory absent at {MODULAR}")

    roles = {
        "recording and recovery": [JOINT + n for n in ("hs_member_write", "hs_member_read",
                                                       "hs_member_rule", "hs_fold_iff")],
        "selection and readback": [RH + n for n in ("polar_select", "joined_return", "joined_readback")],
        "closed models": [JOINT + "hs_fold_exists", JOINT + "hs_response_exists",
                          RH + "joint_model", RH + "joined_model"],
    }
    for role, names in roles.items():
        valid = []
        for name in names:
            if name.startswith(RH) and name not in entries:
                failures.append(f"Missing source for {role} theorem {name}")
            elif name not in records:
                # A missing ledger row for a declared theorem was reported above.
                if name not in entries or entries[name][0] != "theorem":
                    failures.append(f"Missing {role} theorem {name}")
            elif role == "closed models" and records[name][1]:
                failures.append(f"Unexpected outer arguments for {name}")
            else:
                valid.append(name.rsplit(".", 1)[1])
        print(f"  {role}: {len(valid)}/{len(names)} " + ", ".join(valid))
    if failures:
        for item in failures:
            print(item, file=sys.stderr)
        return 1
    print("All named source declarations and required theorem records are covered.")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=DEFAULT,
                        help="kernel.json.gz from an RH audit (default: verification/adjoint-kernel)")
    try:
        sys.exit(check(parser.parse_args().ledger))
    except (OSError, ValueError, TypeError, IndexError, EOFError) as exc:
        sys.exit(f"Coverage check failed: {exc}")
