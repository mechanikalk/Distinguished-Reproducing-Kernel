"""Exercise saved-ledger checks without starting a Lean process."""
import gzip
import json
from replay import SAVED, NS, JOINT, inventory, sources

files, names = sources()
raw = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
inventory(raw, files, names)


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
    key = NS + "views_before_selection"
    row[key][3].append(JOINT + "rax_solution")
    # Recompute group sizes so this test specifically checks the prohibited dependency.
    for label in groups:
        if label[0] != "views_before_selection":
            continue
        seen, todo = set(), [key]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(row[n][3])
        label[1:3] = [len(seen), len(seen & record.keys())]


def extra_motion(row, record, groups):
    for key in ["views_before_selection", "views_select"]:
        record[NS + key][1][-1][3].append("Contact.Motion")


reject("selection used to supply motion", inject_solution, "invokes")
reject("motion added to both inputs", extra_motion, "Different return equation primitives")
reject("conditional existence", lambda r, b, g: b[NS + "views_exists"][1].append(
    ["extra", True, "forall", []]), "Conditional example")
reject("missing counterexample replay", lambda r, b, g: g.pop(3), "Missing isolated replay")
reject("edited earlier comparison", lambda r, b, g: r[NS + "opposed_inputs"].__setitem__(2, "True"),
       "Earlier statement or dependency changed")
