"""Negative controls on the complete recorded statements and dependency ledger."""
import gzip
import json
from check_scope import scope
from replay_trace import SAVED, NS, RH, JOINT, inventory, sources

files, names = sources()
raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
original = inventory(raw, files, names)


def reject(label, change, error):
    rows, records, groups, extra, count = json.loads(raw)
    row = {r[0]: r for r in rows}
    record = {r[0]: r for r in records}
    change(row, record, groups)
    changed = json.dumps([rows, records, groups, extra, count]).encode()
    try:
        inventory(changed, files, names)
    except ValueError as exc:
        if error not in str(exc):
            raise
        print("Rejected", label)
        return
    raise AssertionError("Accepted " + label)


def inject_solution(row, record, groups):
    row[NS + "matrix_newton"][3].append(JOINT + "rax_solution")
    for group in groups:
        seen, todo = set(), [NS + group[0]]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(row[n][3])
        group[1:3] = [len(seen), len(seen & record.keys())]


reject("selection used to prove Newton", inject_solution, "invokes")
reject("changed input for trace selection", lambda r, b, g:
       b[NS + "selected_traces"][1][-1][3].append(NS + "newton"), "Selection changed the input")
reject("conditional example", lambda r, b, g: b[NS + "closed_traces"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("Newton as an extra premise", lambda r, b, g: b[NS + "matrix_newton"][1].append(
    ["newton", True, "forall", [NS + "newton"]]), "Unexpected assumptions")
reject("changed base", lambda r, b, g: r[RH + "directional_motion"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
reject("missing matrix replay", lambda r, b, g: g.pop(5), "Missing isolated replay")


def missing_link():
    entries = json.loads(original["inventory.json"])
    item = next(e for e in entries if e["name"] == "principal_coefficient")
    item["in_groups"].remove("selected_traces")
    try:
        scope(entries)
    except ValueError as exc:
        if "Unrecorded proof" not in str(exc):
            raise
        print("Rejected a manuscript link outside the selected solution")
        return
    raise AssertionError("Accepted an unsupported comparison")


missing_link()
